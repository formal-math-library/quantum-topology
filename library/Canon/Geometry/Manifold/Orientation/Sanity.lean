import Canon.Geometry.Manifold.Orientation
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.FlipLine
import Canon.Lemmas.Manifold.ScaleLine
import Canon.Models.CircleVolumeForm
import Canon.Models.OrientationVolume
import Mathlib.Analysis.Calculus.Deriv.Abs

open scoped Manifold ContDiff TensorProduct

namespace Manifold.OrientationSanity

/-- On a model space every tangent coordinate change is the identity. -/
theorem tangentCoordChange_model {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x y z v : V) : tangentCoordChange 𝓘(ℝ, V) x y z v = v := by
  rw [show tangentCoordChange 𝓘(ℝ, V) x y z = 1 from
    TangentBundle.coordChange_model_space x y z]
  rfl

/-- A constant nonzero top form on a finite-dimensional model space, as a volume form. -/
def constVolumeForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (α : V [⋀^Fin n]→ₗ[ℝ] ℝ) (hα : α ≠ 0) (hn : Module.finrank ℝ V = n) :
    VolumeForm 𝓘(ℝ, V) V n where
  toFun _ := α
  finrank_eq := hn
  ne_zero _ := hα
  contMDiffOn_coord x₀ v := (contMDiffOn_const (c := α v)).congr fun y _ ↦
    congrArg α (funext fun l ↦ tangentCoordChange_model x₀ y y (v l))

/-- The constant volume form takes the value `α` at every point. -/
@[simp] theorem constVolumeForm_toFun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (α : V [⋀^Fin n]→ₗ[ℝ] ℝ) (hα : α ≠ 0)
    (hn : Module.finrank ℝ V = n) (x : V) : (constVolumeForm α hα hn).toFun x = α := rfl

/-- `det` takes the value `1` on the standard basis of `ℝ^d`. -/
theorem detRowAlternating_basisFun (d : ℕ) :
    Matrix.detRowAlternating ⇑(Pi.basisFun ℝ (Fin d)) = 1 := by
  rw [← Pi.basisFun_det]
  exact (Pi.basisFun ℝ (Fin d)).det_self

/-- `det` is a nonzero top form on `ℝ^d`. -/
theorem detRowAlternating_ne_zero (d : ℕ) :
    (Matrix.detRowAlternating : (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ) ≠ 0 := by
  rw [← Pi.basisFun_det]
  exact (Pi.basisFun ℝ (Fin d)).det_ne_zero

/-- The standard volume form `dx₁ ∧ ⋯ ∧ dx_d = det` on `ℝ^d`. -/
noncomputable def stdForm (d : ℕ) : VolumeForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) d :=
  constVolumeForm Matrix.detRowAlternating (detRowAlternating_ne_zero d) (Module.finrank_fin_fun ℝ)

/-- The reversed volume form `-det` on `ℝ^d`. -/
noncomputable def negStdForm (d : ℕ) : VolumeForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) d :=
  constVolumeForm (-Matrix.detRowAlternating) (neg_ne_zero.mpr (detRowAlternating_ne_zero d))
    (Module.finrank_fin_fun ℝ)

/-- The `1`-form `dx` on `ℝ`. -/
noncomputable def dxForm : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) LinearMap.id

/-- `dx` is nonzero: it takes the value `1` on `1`. -/
theorem dxForm_ne_zero : dxForm ≠ 0 := fun h ↦ by
  have := congrArg (fun a ↦ a (fun _ ↦ (1 : ℝ))) h
  simp only [dxForm, Fin.isValue, AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_coe,
    id_eq, AlternatingMap.zero_apply, one_ne_zero] at this

/-- `dx` as a volume form on `ℝ`. -/
noncomputable def dxLine : VolumeForm 𝓘(ℝ) ℝ 1 :=
  constVolumeForm dxForm dxForm_ne_zero (Module.finrank_self ℝ)

/-- The coordinate `1`-form `dx_j` on the plane. -/
noncomputable def coordForm (j : Fin 2) : (Fin 2 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1) (LinearMap.proj j)

/-- `dx_j` reads off the `j`-th coordinate of its argument. -/
@[simp] theorem coordForm_apply (j : Fin 2) (w : Fin 1 → Fin 2 → ℝ) : coordForm j w = w 0 j := by
  simp only [coordForm, Fin.isValue, AlternatingMap.ofSubsingleton_apply_apply,
    LinearMap.coe_proj, Function.eval]

/-- `dx_j` is nonzero: it takes the value `1` on `e_j`. -/
theorem coordForm_ne_zero (j : Fin 2) : coordForm j ≠ 0 := fun h ↦ by
  have := congrArg (fun a ↦ a (fun _ ↦ Pi.single j 1)) h
  simp only [coordForm_apply, Pi.single_eq_same, AlternatingMap.zero_apply, one_ne_zero] at this

/-- The `i`-th coordinate axis `t ↦ t eᵢ` of the plane. -/
noncomputable def axis (i : Fin 2) : ℝ →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i 1)

/-- The `j`-th coordinate of `t eᵢ`. -/
theorem axis_apply (i : Fin 2) (t : ℝ) (j : Fin 2) : axis i t j = if j = i then t else 0 := by
  simp only [axis, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `dx_j` as a coorientation form of the `i`-th axis (`j ≠ i`). -/
noncomputable def axisForm (i j : Fin 2) (hij : i ≠ j) :
    NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) (axis i) 1 where
  toFun _ := coordForm j
  finrank_add := by rw [Module.finrank_self, Module.finrank_fin_fun]
  injective_mfderiv p s t hst := by
    rw [(axis i).mfderiv_eq] at hst
    have h := (axis_apply i s i).symm.trans ((congrFun hst i).trans (axis_apply i t i))
    exact (if_pos rfl).symm.trans (h.trans (if_pos rfl))
  ne_zero _ := coordForm_ne_zero j
  eq_zero_of_mem p w l hw := by
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hw
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rw [ContinuousLinearMap.coe_coe, (axis i).mfderiv_eq] at ht
    change w 0 j = 0
    exact (congrFun ht.symm j).trans ((axis_apply i t j).trans (if_neg hij.symm))
  contMDiffOn_coord p₀ v := (contMDiffOn_const (c := coordForm j v)).congr fun y _ ↦
    congrArg (coordForm j)
      (funext fun l ↦ tangentCoordChange_model (axis i p₀) (axis i y) (axis i y) (v l))

/-- `dx_j` as the fibre orientation of the projection `x ↦ xᵢ` of the plane (`j ≠ i`),
whose vertical space is the `j`-th axis. -/
noncomputable def projVertical (i j : Fin 2) (hij : i ≠ j) :
    VerticalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) 1 where
  toFun _ := coordForm j
  finrank_add := by rw [Module.finrank_self, Module.finrank_fin_fun]
  contMDiff := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contMDiff
  surjective_mfderiv x := by
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).mfderiv_eq]
    exact fun (r : ℝ) ↦ ⟨(Pi.single i r : Fin 2 → ℝ), Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℝ) i r⟩
  ne_zero_ker x := ⟨fun _ ↦ Pi.single j 1, fun _ ↦ LinearMap.mem_ker.mpr <| by
      rw [ContinuousLinearMap.coe_coe,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).mfderiv_eq]
      exact Pi.single_eq_of_ne hij 1,
    by
      change coordForm j (fun _ ↦ Pi.single j 1) ≠ 0
      rw [coordForm_apply, Pi.single_eq_same]
      exact one_ne_zero⟩
  contMDiffOn_coord x₀ v := (contMDiffOn_const (c := coordForm j v)).congr fun y _ ↦
    congrArg (coordForm j) (funext fun l ↦ tangentCoordChange_model x₀ y y (v l))

/-- The constant `0`-form `1` as the fibre orientation of `id : ℝ → ℝ` (fibre dimension
`0`). -/
noncomputable def idVertical : VerticalForm 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) 0 where
  toFun _ := AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1
  finrank_add := rfl
  contMDiff := contMDiff_id
  surjective_mfderiv x := by rw [mfderiv_id]; exact fun r ↦ ⟨r, rfl⟩
  ne_zero_ker _ := ⟨Fin.elim0, fun i ↦ i.elim0, one_ne_zero⟩
  contMDiffOn_coord _ _ := (contMDiffOn_const (c := (1 : ℝ))).congr fun _ _ ↦ rfl

/-- The constant `0`-form `1` as a coorientation form of `id : ℝ → ℝ` (codimension
`0`). -/
noncomputable def idNormalForm : NormalForm 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) 0 where
  toFun _ := AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1
  finrank_add := rfl
  injective_mfderiv p := by rw [mfderiv_id]; exact fun _ _ h ↦ h
  ne_zero _ h := one_ne_zero (congrArg (fun a ↦ a Fin.elim0) h)
  eq_zero_of_mem _ _ j := j.elim0
  contMDiffOn_coord _ _ := (contMDiffOn_const (c := (1 : ℝ))).congr fun _ _ ↦ rfl

/-- The wedge of a `1`-form with the constant `0`-form `1` is the `1`-form. -/
theorem wedge_fin_zero {V : Type*} [AddCommMonoid V] [Module ℝ V] (a : V [⋀^Fin 1]→ₗ[ℝ] ℝ)
    (v : Fin 1 → V) :
    ((LinearMap.mul' ℝ ℝ).compAlternatingMap
      (a.domCoprod (AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1))).domDomCongr
        finSumFinEquiv v = a v := by
  have hall : ∀ σ : Equiv.Perm (Fin 1 ⊕ Fin 0), σ = 1 := by decide
  have hsum : ∀ g : Equiv.Perm.ModSumCongr (Fin 1) (Fin 0) → ℝ ⊗[ℝ] ℝ,
      ∑ σ, g σ = g (Quotient.mk'' 1) := by
    intro g
    refine Finset.sum_eq_single _ (fun σ _ hσ ↦ ?_) fun h ↦ absurd (Finset.mem_univ _) h
    induction σ using Quotient.inductionOn' with
    | h σ => exact absurd (congrArg Quotient.mk'' (hall σ)) hσ
  rw [AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, hsum]
  simp only [AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul, Nat.add_zero,
    MultilinearMap.domDomCongr_apply, Equiv.Perm.coe_one, id_eq, Function.comp_apply,
    MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap,
    AlternatingMap.constOfIsEmpty_apply, Function.const_apply, LinearMap.mul'_apply, mul_one]
  exact congrArg a (funext fun i ↦ congrArg v (Subsingleton.elim _ _))

/-- The wedge of two `1`-forms: `(a ∧ b)(v₀, v₁) = a(v₀) b(v₁) - a(v₁) b(v₀)`. -/
theorem wedge_fin_one {V : Type*} [AddCommMonoid V] [Module ℝ V] (a b : V [⋀^Fin 1]→ₗ[ℝ] ℝ)
    (v : Fin 2 → V) :
    ((LinearMap.mul' ℝ ℝ).compAlternatingMap (a.domCoprod b)).domDomCongr finSumFinEquiv v =
      a (fun _ ↦ v 0) * b (fun _ ↦ v 1) - a (fun _ ↦ v 1) * b (fun _ ↦ v 0) := by
  have hall : ∀ σ : Equiv.Perm (Fin 1 ⊕ Fin 1),
      σ = 1 ∨ σ = Equiv.swap (Sum.inl 0) (Sum.inr 0) := by decide
  have hne : @Ne (Equiv.Perm.ModSumCongr (Fin 1) (Fin 1)) (Quotient.mk'' 1)
      (Quotient.mk'' (Equiv.swap (Sum.inl 0) (Sum.inr 0))) := by
    intro h
    obtain ⟨⟨σ₁, σ₂⟩, hσ⟩ := QuotientGroup.eq.mp h
    have := congrArg (fun τ : Equiv.Perm (Fin 1 ⊕ Fin 1) ↦ τ (Sum.inl 0)) hσ
    simp only [Equiv.Perm.sumCongrHom_apply, Fin.isValue, Equiv.sumCongr_apply, Sum.map_inl,
      inv_one, one_mul, Equiv.swap_apply_left, reduceCtorEq] at this
  have hs0 : ∀ i : Fin 1,
      Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) (Sum.inl i) = Sum.inr 0 := by decide
  have hs1 : ∀ i : Fin 1,
      Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) (Sum.inr i) = Sum.inl 0 := by decide
  have h0 : ∀ i : Fin 1, (finSumFinEquiv (Sum.inl i) : Fin (1 + 1)) = 0 := by decide
  have h1 : ∀ i : Fin 1, (finSumFinEquiv (Sum.inr i) : Fin (1 + 1)) = 1 := by decide
  have hsum : ∀ g : Equiv.Perm.ModSumCongr (Fin 1) (Fin 1) → ℝ ⊗[ℝ] ℝ,
      ∑ σ, g σ = g (Quotient.mk'' 1) + g (Quotient.mk'' (Equiv.swap (Sum.inl 0) (Sum.inr 0))) := by
    intro g
    refine Finset.sum_eq_add _ _ hne ?_
      (by simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff])
      (by simp only [Fin.isValue, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff])
    rintro ⟨σ⟩ - ⟨h1, h2⟩
    rcases hall σ with rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
  rw [AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply]
  rw [hsum]
  simp only [AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul, Nat.reduceAdd,
    MultilinearMap.domDomCongr_apply, Equiv.Perm.coe_one, id_eq, Function.comp_apply,
    MultilinearMap.domCoprod_apply, h0, Fin.isValue, AlternatingMap.coe_multilinearMap, h1,
    Equiv.Perm.sign_swap', reduceCtorEq, ↓reduceIte, Units.neg_smul, neg_apply, hs0, hs1, map_add,
    LinearMap.mul'_apply, map_neg, sub_eq_add_neg]

/-- On `ℝ^d` the form `dx₁ ∧ ⋯ ∧ dx_d` gives at every point the standard orientation
(that of the standard basis). -/
theorem stdForm_orientation (d : ℕ) (x : Fin d → ℝ) :
    rayOfNeZero ℝ ((stdForm d).toFun x) ((stdForm d).ne_zero x) =
      (Pi.basisFun ℝ (Fin d)).orientation := by
  rw [Module.Basis.orientation]
  exact (ray_eq_iff _ _).2 (by rw [Pi.basisFun_det]; exact SameRay.refl _)

/-- Non-instance: `det` and `-det` define different orientations of `ℝ^d` (for every `d`,
including `d = 0`, where they are the signs `+1` and `-1`). -/
theorem stdForm_ne_negStdForm (d : ℕ) :
    (⟦stdForm d⟧ : FormOrientation 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) d) ≠ ⟦negStdForm d⟧ := by
  intro h
  have h' : ∀ x, SameRay ℝ ((stdForm d).toFun x) ((negStdForm d).toFun x) := Quotient.exact h
  obtain ⟨r₁, r₂, h₁, h₂, h⟩ :=
    (h' 0).exists_pos ((stdForm d).ne_zero 0) ((negStdForm d).ne_zero 0)
  have key : ∀ a b : (Fin d → ℝ) [⋀^Fin d]→ₗ[ℝ] ℝ, a = Matrix.detRowAlternating →
      b = -Matrix.detRowAlternating → r₁ • a = r₂ • b → False := by
    rintro a b rfl rfl hab
    have := congrArg (fun c ↦ c ⇑(Pi.basisFun ℝ (Fin d))) hab
    simp only [AlternatingMap.smul_apply, AlternatingMap.neg_apply, detRowAlternating_basisFun,
      smul_eq_mul] at this
    linarith
  exact key _ _ rfl rfl h

/-- Non-instance (degree): a volume form on the plane has degree `2`; there is none of degree `1`,
although `dx` is a nowhere-vanishing smooth `1`-form. -/
theorem isEmpty_volumeForm_plane_one :
    IsEmpty (VolumeForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) 1) :=
  ⟨fun vol ↦ by
    have h := vol.finrank_eq
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, OfNat.ofNat_ne_one] at h⟩

/-- Non-instance: `x dx` vanishes at `0`, so it is not a volume form on `ℝ`. -/
theorem not_volumeForm_x_dx :
    ¬ ∃ vol : VolumeForm 𝓘(ℝ) ℝ 1, ∀ (x : ℝ) (v : Fin 1 → ℝ), vol.toFun x v = x * v 0 := by
  rintro ⟨vol, hvol⟩
  apply vol.ne_zero 0
  refine AlternatingMap.ext fun v ↦ ?_
  exact (hvol 0 v).trans (zero_mul _)

/-- Rule (A.1), tangent first: the `x`-axis of the standard plane, oriented by `dx`, has
coorientation `dy`, because `(e₁, e₂)` is positive. -/
theorem dy_isCoorientationOf_xAxis :
    (axisForm 0 1 (by decide)).IsCoorientationOf dxLine (stdForm 2) rfl := by
  have e0 : ∀ (a b : Fin 1 → Fin 2 → ℝ), Fin.append a b (Fin.cast (rfl : 2 = 1 + 1) 0) = a 0 :=
    fun a b ↦ Fin.append_left a b 0
  have e1 : ∀ (a b : Fin 1 → Fin 2 → ℝ), Fin.append a b (Fin.cast (rfl : 2 = 1 + 1) 1) = b 0 :=
    fun a b ↦ Fin.append_right a b 0
  have key : ∀ (v : Fin 1 → ℝ) (w : Fin 1 → Fin 2 → ℝ), dxForm v * coordForm 1 w =
      1 * Matrix.det (Matrix.of fun j : Fin 2 ↦
        Fin.append (fun l ↦ axis 0 (v l)) w (Fin.cast (rfl : 2 = 1 + 1) j)) := by
    intro v w
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, e0, e1, axis_apply, coordForm_apply, dxForm,
      AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, sub_zero, one_mul]
  intro p
  refine ⟨1, one_pos, fun v w ↦ ?_⟩
  rw [(axis 0).mfderiv_eq]
  exact key v w

/-- Non-instance (degree): the `x`-axis of the plane has codimension `1`, so it has no coorientation
form of degree `0`, although the constant `0`-form `1` is nonzero and kills no argument. -/
theorem isEmpty_normalForm_xAxis_zero :
    IsEmpty (NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) (axis 0) 0) :=
  ⟨fun η ↦ by
    have h := η.finrank_add
    rw [Module.finrank_self, Module.finrank_fin_fun] at h
    omega⟩

/-- Degenerate (codimension `0`): along `id : ℝ → ℝ` the constant `0`-form `1` is a coorientation
compatible by (A.1) with `dx` on the source and `dx` on the target. -/
theorem idNormalForm_isCoorientationOf : idNormalForm.IsCoorientationOf dxLine dxLine rfl := by
  intro p
  refine ⟨1, one_pos, fun v w ↦ ?_⟩
  rw [mfderiv_id]
  exact (mul_one _).trans ((congrArg dxForm (funext fun l ↦ (Fin.append_left v w l).symm)).trans
    (one_mul _).symm)

/-- Non-instance: `dx` is not a coorientation form of the `x`-axis, since it does not kill the
tangent vector `e₁`. -/
theorem not_normalForm_dx_xAxis :
    ¬ ∃ η : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) (axis 0) 1,
      ∀ (p : ℝ) (w : Fin 1 → Fin 2 → ℝ), η.toFun p w = w 0 0 := by
  rintro ⟨η, hη⟩
  have := η.eq_zero_of_mem 0 (fun _ ↦ axis 0 1) 0
    (LinearMap.mem_range.mpr
      ⟨(1 : ℝ), by rw [ContinuousLinearMap.coe_coe, (axis 0).mfderiv_eq]; rfl⟩)
  simp only [Fin.isValue, hη, axis_apply, ↓reduceIte, one_ne_zero] at this

/-- Pulling back along the identity `N → N` (transversal to everything) returns the
coorientation itself. -/
theorem pullback_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] {f : M → N} {k : ℕ}
    (η : NormalForm I J f k) (p : M) :
    η.pullback (K := J) id ⟨(f p, p), rfl⟩ = η.toFun p := by
  refine AlternatingMap.ext fun w ↦ ?_
  show η.toFun p (fun i ↦ ContinuousLinearMap.toLinearMap
    (@id (F →L[ℝ] F) (mfderiv J J (@id N) (f p))) (w i)) = η.toFun p w
  rw [mfderiv_id]
  rfl

/-- The pulled-back coorientation kills the tangent vectors of the preimage, the `w` with
`dπ w ∈ df(TM)`. -/
theorem pullback_eq_zero_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] {f : M → N} {k : ℕ}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] (η : NormalForm I J f k) (π : P → N)
    (z : {z : P × M // π z.1 = f z.2}) (w : Fin k → TangentSpace K z.1.1) (j : Fin k)
    (hw : (mfderiv K J π z.1.1 (w j) : F) ∈
      LinearMap.range (mfderiv I J f z.1.2 : TangentSpace I z.1.2 →ₗ[ℝ] TangentSpace J (f z.1.2))) :
    η.pullback π z w = 0 :=
  η.eq_zero_of_mem z.1.2 (fun i ↦ mfderiv K J π z.1.1 (w i)) j hw

/-- Degenerate (not transversal): pulling back a coorientation form of positive degree along a
constant map gives the zero family, since `dπ = 0`. -/
theorem pullback_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] [IsManifold J ∞ N] {f : M → N} {k : ℕ}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] (η : NormalForm I J f (k + 1)) (c : N)
    (z : {z : P × M // (fun _ : P ↦ c) z.1 = f z.2}) :
    η.pullback (K := K) (fun _ : P ↦ c) z = 0 := by
  refine AlternatingMap.ext fun w ↦ ?_
  show η.toFun z.1.2 (fun i ↦ ContinuousLinearMap.toLinearMap
    (@id (E' →L[ℝ] F) (mfderiv K J (fun _ : P ↦ c) z.1.1)) (w i)) = 0
  rw [mfderiv_const]
  exact (η.toFun z.1.2).map_coord_zero 0 rfl

/-- The `x`-axis cooriented by `dy`, meeting the `y`-axis cooriented by `dx`: the intersection
point is cooriented by `dy ∧ dx`, which is `-1` on `(e₁, e₂)`. -/
theorem transverseInter_xAxis_yAxis :
    (axisForm 0 1 (by decide)).transverseInter (axisForm 1 0 (by decide))
      ⟨(0, 0), by simp only [Fin.isValue, map_zero]⟩ ![Pi.single 0 1, Pi.single 1 1] = -1 :=
  (wedge_fin_one (coordForm 1) (coordForm 0) ![Pi.single 0 1, Pi.single 1 1]).trans
    (by simp only [Fin.isValue, Matrix.cons_val_zero, coordForm_apply, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_ne_one, mul_zero, Pi.single_eq_same, mul_one, zero_sub])

/-- The other order: `dx ∧ dy` is `+1` on `(e₁, e₂)`, so the intersection coorientation depends
on the order of the factors. -/
theorem transverseInter_yAxis_xAxis :
    (axisForm 1 0 (by decide)).transverseInter (axisForm 0 1 (by decide))
      ⟨(0, 0), by simp only [Fin.isValue, map_zero]⟩ ![Pi.single 0 1, Pi.single 1 1] = 1 :=
  (wedge_fin_one (coordForm 0) (coordForm 1) ![Pi.single 0 1, Pi.single 1 1]).trans
    (by simp only [Fin.isValue, Matrix.cons_val_zero, coordForm_apply, Pi.single_eq_same,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne, one_ne_zero, mul_zero, sub_zero])

/-- Degenerate (not transverse): the self-intersection of the `x`-axis cooriented by `dy` is
`dy ∧ dy = 0`. -/
theorem transverseInter_self_xAxis (p : ℝ) :
    (axisForm 0 1 (by decide)).transverseInter (axisForm 0 1 (by decide)) ⟨(p, p), rfl⟩ = 0 :=
  AlternatingMap.ext fun v ↦ (wedge_fin_one (coordForm 1) (coordForm 1) v).trans
    (by rw [mul_comm, sub_self, AlternatingMap.zero_apply])

/-- For the trivial bundle `ℝ × ℝ → ℝ`, `(x, y) ↦ x`, with base form `dx` and fibre form
`dy`, `o(B) ∧ o(F)` is the product orientation `dx ∧ dy = det`. -/
theorem totalSpaceForm_fst (x : Fin 2 → ℝ) :
    dxLine.totalSpaceForm (K := 𝓘(ℝ, Fin 2 → ℝ)) (ContinuousLinearMap.proj (R := ℝ) 0)
      (projVertical 0 1 (by decide)) x = Matrix.detRowAlternating := by
  have key : ∀ v : Fin 2 → Fin 2 → ℝ, ((LinearMap.mul' ℝ ℝ).compAlternatingMap
      ((dxForm.compLinearMap (ContinuousLinearMap.toLinearMap (@id ((Fin 2 → ℝ) →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ ℝ) 0) x)))).domCoprod (coordForm 1))).domDomCongr
        finSumFinEquiv v = Matrix.det (Matrix.of v) := fun v ↦ by
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).mfderiv_eq, wedge_fin_one,
      Matrix.det_fin_two]
    simp only [dxForm, Fin.isValue, id_eq, ContinuousLinearMap.coe_proj,
      AlternatingMap.compLinearMap_apply, LinearMap.coe_proj, Function.eval,
      AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_coe, coordForm_apply, Matrix.of_apply,
      sub_right_inj]
    ring
  refine AlternatingMap.ext fun v ↦ ?_
  exact key v

/-- Base first, not coordinates first: for the bundle `(x, y) ↦ y` with base form `dy` and fibre
form `dx`, the total space is oriented by `dy ∧ dx = -det`. -/
theorem totalSpaceForm_snd (x : Fin 2 → ℝ) :
    dxLine.totalSpaceForm (K := 𝓘(ℝ, Fin 2 → ℝ)) (ContinuousLinearMap.proj (R := ℝ) 1)
      (projVertical 1 0 (by decide)) x = -Matrix.detRowAlternating := by
  have key : ∀ v : Fin 2 → Fin 2 → ℝ, ((LinearMap.mul' ℝ ℝ).compAlternatingMap
      ((dxForm.compLinearMap (ContinuousLinearMap.toLinearMap (@id ((Fin 2 → ℝ) →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ ℝ) 1) x)))).domCoprod (coordForm 0))).domDomCongr
        finSumFinEquiv v = -Matrix.det (Matrix.of v) := fun v ↦ by
    rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).mfderiv_eq, wedge_fin_one,
      Matrix.det_fin_two]
    simp only [dxForm, Fin.isValue, id_eq, ContinuousLinearMap.coe_proj,
      AlternatingMap.compLinearMap_apply, LinearMap.coe_proj, Function.eval,
      AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_coe, coordForm_apply, Matrix.of_apply,
      neg_sub, sub_right_inj]
    ring
  refine AlternatingMap.ext fun v ↦ ?_
  exact key v

/-- Degenerate (fibre dimension `0`): for `π = id : ℝ → ℝ` with the constant fibre form `1`, the
total-space form is the base form `dx` itself. -/
theorem totalSpaceForm_id (x : ℝ) :
    dxLine.totalSpaceForm (K := 𝓘(ℝ)) id idVertical x = dxLine.toFun x := by
  refine AlternatingMap.ext fun v ↦ (wedge_fin_zero (dxForm.compLinearMap
    (ContinuousLinearMap.toLinearMap (@id (ℝ →L[ℝ] ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (@id ℝ) x)))) v).trans ?_
  show dxForm (fun i ↦ ContinuousLinearMap.toLinearMap
    (@id (ℝ →L[ℝ] ℝ) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (@id ℝ) x)) (v i)) = dxForm v
  rw [mfderiv_id]
  rfl

end Manifold.OrientationSanity

open scoped Manifold ContDiff

namespace Manifold.OrientationParabola

open Manifold.OrientationSanity

/-- The parabola `t ↦ (t, t²)` in the plane.
Witness: uncited. -/
noncomputable def parabola (t : ℝ) : Fin 2 → ℝ := axis 0 t + (t * t) • Pi.single 1 1

/-- The derivative of the parabola at `t` sends `s` to `(s, 2ts)`.
Witness: uncited. -/
theorem mfderiv_parabola_apply (t s : ℝ) (j : Fin 2) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola t s j = if j = 0 then s else 2 * t * s := by
  have h : HasFDerivAt parabola (axis 0 + (t • ContinuousLinearMap.id ℝ ℝ +
      t • ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 1 1 : Fin 2 → ℝ)) t :=
    (axis 0).hasFDerivAt.add (((hasFDerivAt_id t).mul (hasFDerivAt_id t)).smul_const _)
  rw [mfderiv_eq_fderiv, h.fderiv]
  change (axis 0 s + ((t • ContinuousLinearMap.id ℝ ℝ + t • ContinuousLinearMap.id ℝ ℝ) s) •
    (Pi.single 1 1 : Fin 2 → ℝ)) j = _
  fin_cases j <;> (simp [axis_apply]; try ring)

/-- The coorientation form `dy - 2t dx` of the parabola at `t`.
Witness: uncited. -/
noncomputable def parabolaCoform (t : ℝ) : (Fin 2 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  coordForm 1 - (2 * t) • coordForm 0

/-- `(dy - 2t dx)(w) = w₁ - 2t w₀`.
Witness: uncited. -/
theorem parabolaCoform_apply (t : ℝ) (w : Fin 1 → Fin 2 → ℝ) :
    parabolaCoform t w = w 0 1 - 2 * t * w 0 0 := by
  simp [parabolaCoform, coordForm_apply]

/-- The parabola `t ↦ (t, t²)` cooriented by the non-constant normal form `dy - 2t dx`.
An instance of the notion of normal form in Watanabe, Appendix A, printed and pdf page 70; the
source gives no example.
`dy - 2t dx` is `√(1+4t²)` times the Hodge star of the arc-length form (not formalized here).
Degree 1, one chart. -/
noncomputable def parabolaNormalForm : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola 1 where
  toFun t := parabolaCoform t
  finrank_add := by rw [Module.finrank_self, Module.finrank_fin_fun]
  injective_mfderiv t s s' h := by
    have h0 := congrFun h 0
    erw [mfderiv_parabola_apply, mfderiv_parabola_apply, if_pos rfl, if_pos rfl] at h0
    exact h0
  ne_zero t h := by
    have := congrArg (fun a ↦ a (fun _ ↦ (Pi.single 1 1 : Fin 2 → ℝ))) h
    erw [parabolaCoform_apply] at this
    simp at this
    exact one_ne_zero this
  eq_zero_of_mem t w l hw := by
    obtain ⟨s, hs⟩ := LinearMap.mem_range.mp hw
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rw [ContinuousLinearMap.coe_coe] at hs
    change parabolaCoform t w = 0
    have a : mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola t s 0 = s :=
      (mfderiv_parabola_apply t s 0).trans (if_pos rfl)
    have b : mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola t s 1 = 2 * t * (show ℝ from s) :=
      (mfderiv_parabola_apply t s 1).trans (if_neg (by decide))
    erw [parabolaCoform_apply, ← hs, a, b]
    exact sub_self _
  contMDiffOn_coord t₀ v := by
    have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ v 0 1 - 2 * t * v 0 0) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    refine hs.contMDiffOn.congr fun t _ ↦ ?_
    change parabolaCoform t _ = _
    erw [parabolaCoform_apply]
    simp only [tangentCoordChange_model]

/-- The submersion `(x, y) ↦ y - x²` of the plane onto the line; its fibres are parabolas.
Witness: uncited. -/
noncomputable def parabolaSubmersion (z : Fin 2 → ℝ) : ℝ := z 1 - z 0 * z 0

/-- The derivative of `(x, y) ↦ y - x²` at `z` sends `w` to `w₁ - 2 z₀ w₀`.
Witness: uncited. -/
theorem mfderiv_parabolaSubmersion_apply (z w : Fin 2 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) parabolaSubmersion z w = w 1 - 2 * z 0 * w 0 := by
  have h : HasFDerivAt parabolaSubmersion (ContinuousLinearMap.proj (1 : Fin 2) -
      (z 0 • ContinuousLinearMap.proj (0 : Fin 2) +
        z 0 • ContinuousLinearMap.proj (0 : Fin 2))) z :=
    (hasFDerivAt_apply (𝕜 := ℝ) 1 z).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) 0 z).mul (hasFDerivAt_apply (𝕜 := ℝ) 0 z))
  rw [mfderiv_eq_fderiv]
  erw [h.fderiv]
  change w 1 - (z 0 * w 0 + z 0 * w 0) = _
  ring

/-- The fibre form `dx + 2x dy` at `(x, y)`.
Witness: uncited. -/
noncomputable def parabolaFibreForm (z : Fin 2 → ℝ) : (Fin 2 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  coordForm 0 + (2 * z 0) • coordForm 1

/-- `(dx + 2x dy)(w) = w₀ + 2x w₁`.
Witness: uncited. -/
theorem parabolaFibreForm_apply (z : Fin 2 → ℝ) (w : Fin 1 → Fin 2 → ℝ) :
    parabolaFibreForm z w = w 0 0 + 2 * z 0 * w 0 1 := by
  simp [parabolaFibreForm, coordForm_apply]

/-- The fibres of `(x, y) ↦ y - x²` oriented by `dx + 2x dy` (the constant form `dx` would also
do; what varies in earnest is the vertical line `(1, 2x)`), which takes the value `1 + 4x²` on the
vertical vector `(1, 2x)`.
An instance of the notion of vertical form in Watanabe, Appendix A, printed and pdf page 70; the
source gives no example. -/
noncomputable def parabolaVerticalForm :
    VerticalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabolaSubmersion 1 where
  toFun z := parabolaFibreForm z
  finrank_add := by rw [Module.finrank_self, Module.finrank_fin_fun]
  contMDiff := contMDiff_iff_contDiff.mpr (by unfold parabolaSubmersion; fun_prop)
  surjective_mfderiv z := fun (r : ℝ) ↦ ⟨(Pi.single 1 r : Fin 2 → ℝ), by
    erw [mfderiv_parabolaSubmersion_apply]
    change (Pi.single 1 r : Fin 2 → ℝ) 1 - 2 * z 0 * (Pi.single 1 r : Fin 2 → ℝ) 0 = r
    simp⟩
  ne_zero_ker z := ⟨fun _ ↦ ![1, 2 * z 0], fun _ ↦ LinearMap.mem_ker.mpr <| by
      erw [ContinuousLinearMap.coe_coe, mfderiv_parabolaSubmersion_apply]
      change (![1, 2 * z 0] : Fin 2 → ℝ) 1 - 2 * z 0 * (![1, 2 * z 0] : Fin 2 → ℝ) 0 = 0
      simp,
    by
      change parabolaFibreForm z _ ≠ 0
      erw [parabolaFibreForm_apply]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (z 0)]⟩
  contMDiffOn_coord z₀ v := by
    have hs : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞
        (fun z : Fin 2 → ℝ ↦ v 0 0 + 2 * z 0 * v 0 1) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    refine hs.contMDiffOn.congr fun z _ ↦ ?_
    change parabolaFibreForm z _ = _
    erw [parabolaFibreForm_apply]
    simp only [tangentCoordChange_model]

/-- The coorientation form of the parabola varies with the point.
Witness: uncited. -/
theorem parabolaNormalForm_nonconst :
    parabolaNormalForm.toFun 0 ≠ parabolaNormalForm.toFun 1 := fun h ↦ by
  have := congrArg (fun a ↦ a (fun _ ↦ (Pi.single 0 1 : Fin 2 → ℝ))) h
  change parabolaCoform 0 _ = parabolaCoform 1 _ at this
  rw [parabolaCoform_apply, parabolaCoform_apply] at this
  simp at this

/-- The fibre form varies with the point.
Witness: uncited. -/
theorem parabolaVerticalForm_nonconst :
    parabolaVerticalForm.toFun 0 ≠ parabolaVerticalForm.toFun (Pi.single 0 1) := fun h ↦ by
  have := congrArg (fun a ↦ a (fun _ ↦ (Pi.single 1 1 : Fin 2 → ℝ))) h
  change parabolaFibreForm 0 _ = parabolaFibreForm (Pi.single 0 1) _ at this
  rw [parabolaFibreForm_apply, parabolaFibreForm_apply] at this
  simp at this

/-- Rule (A.1) at the term. -/
theorem parabolaNormalForm_isCoorientationOf :
    parabolaNormalForm.IsCoorientationOf dxLine (stdForm 2) rfl := by
  have e0 : ∀ (a b : Fin 1 → Fin 2 → ℝ), Fin.append a b (Fin.cast (rfl : 2 = 1 + 1) 0) = a 0 :=
    fun a b ↦ Fin.append_left a b 0
  have e1 : ∀ (a b : Fin 1 → Fin 2 → ℝ), Fin.append a b (Fin.cast (rfl : 2 = 1 + 1) 1) = b 0 :=
    fun a b ↦ Fin.append_right a b 0
  intro p
  have key : ∀ g : ℝ → Fin 2 → ℝ, (∀ s, g s 0 = s) → (∀ s, g s 1 = 2 * p * s) →
      ∀ (v : Fin 1 → ℝ) (w : Fin 1 → Fin 2 → ℝ), dxForm v * parabolaCoform p w =
        1 * Matrix.det (Matrix.of fun j : Fin 2 ↦
          Fin.append (fun l ↦ g (v l)) w (Fin.cast (rfl : 2 = 1 + 1) j)) := by
    intro g g0 g1 v w
    rw [Matrix.det_fin_two, parabolaCoform_apply]
    simp only [Matrix.of_apply, e0, e1, g0, g1, dxForm, AlternatingMap.ofSubsingleton_apply_apply,
      LinearMap.id_apply]
    ring
  refine ⟨1, one_pos, fun v w ↦ ?_⟩
  exact key (fun s ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola p s)
    (fun s ↦ (mfderiv_parabola_apply p s 0).trans (if_pos rfl))
    (fun s ↦ (mfderiv_parabola_apply p s 1).trans (if_neg (by decide))) v w

/-- No constant form coorients the parabola: a `1`-form killing the tangent lines `(1, 0)` at
`t = 0` and `(1, 2)` at `t = 1` is zero. -/
theorem not_normalForm_const_parabola :
    ¬ ∃ (η : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola 1)
      (α : (Fin 2 → ℝ) [⋀^Fin 1]→ₗ[ℝ] ℝ),
        ∀ (t : ℝ) (w : Fin 1 → Fin 2 → ℝ), η.toFun t w = α w := by
  rintro ⟨η, α, hη⟩
  obtain ⟨f, rfl⟩ := (AlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)).surjective α
  have tangent : ∀ t : ℝ, f (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola t (1 : ℝ)) = 0 := fun t ↦
    (hη t _).symm.trans (η.eq_zero_of_mem t
      (fun _ ↦ mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola t (1 : ℝ)) 0
      (LinearMap.mem_range.mpr ⟨(1 : ℝ), rfl⟩))
  have hv : ∀ t : ℝ,
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabola t (1 : ℝ) : Fin 2 → ℝ) = ![1, 2 * t] := fun t ↦ by
    funext j
    rw [mfderiv_parabola_apply]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      mul_one, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  have tangent' : ∀ t : ℝ, f ![1, 2 * t] = 0 := fun t ↦
    (congrArg f (hv t)).symm.trans (tangent t)
  have hw : ∀ u : Fin 2 → ℝ, u = (u 0 - u 1 / 2) • ![1, 2 * 0] + (u 1 / 2) • ![1, 2 * 1] :=
    fun u ↦ by
      funext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.succ_eq_add_one,
        Nat.reduceAdd, mul_zero, Matrix.smul_cons, smul_eq_mul, mul_one, Matrix.smul_empty,
        isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, IsUnit.div_mul_cancel,
        Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_add_cancel, zero_add]
  apply η.ne_zero 0
  refine AlternatingMap.ext fun w ↦ (hη 0 w).trans ?_
  change f (w 0) = 0
  rw [hw (w 0), map_add, map_smul, map_smul, tangent', tangent', smul_zero, smul_zero, add_zero]

/-- The derivative of `(x, y) ↦ y - x²` is onto the line at every point: the map is a
submersion. -/
theorem mfderiv_parabolaSubmersion_surjective (z : Fin 2 → ℝ) :
    Function.Surjective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) parabolaSubmersion z) := by
  have h : ∀ s : ℝ,
      (Pi.single 1 s : Fin 2 → ℝ) 1 - 2 * z 0 * (Pi.single 1 s : Fin 2 → ℝ) 0 = s :=
    fun s ↦ by
      simp only [Fin.isValue, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, mul_zero, sub_zero]
  exact fun r ↦ ⟨Pi.single 1 r, (mfderiv_parabolaSubmersion_apply z _).trans (h r)⟩

/-- Display (A.4) at the term, base first. -/
theorem totalSpaceForm_parabola (z : Fin 2 → ℝ) :
    dxLine.totalSpaceForm (K := 𝓘(ℝ, Fin 2 → ℝ)) parabolaSubmersion parabolaVerticalForm z =
      (-(1 + 4 * (z 0 * z 0))) • Matrix.detRowAlternating := by
  have key : ∀ g : (Fin 2 → ℝ) → ℝ, (∀ u, g u = u 1 - 2 * z 0 * u 0) →
      ∀ v : Fin 2 → Fin 2 → ℝ,
        dxForm (fun _ ↦ g (v 0)) * parabolaFibreForm z (fun _ ↦ v 1) -
          dxForm (fun _ ↦ g (v 1)) * parabolaFibreForm z (fun _ ↦ v 0) =
        (-(1 + 4 * (z 0 * z 0))) * Matrix.det (Matrix.of v) := by
    intro g hg v
    rw [Matrix.det_fin_two, parabolaFibreForm_apply, parabolaFibreForm_apply]
    simp only [dxForm, AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_apply, hg,
      Matrix.of_apply]
    ring
  refine AlternatingMap.ext fun v ↦ (wedge_fin_one _ (parabolaVerticalForm.toFun z) v).trans ?_
  exact key (fun u ↦ mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) parabolaSubmersion z u)
    (mfderiv_parabolaSubmersion_apply z) v

/-- The pulled-back form `π*dt = dy - 2x dx` does not orient the fibres of `(x, y) ↦ y - x²`: it
dies on every vertical vector. -/
theorem not_verticalForm_pullback_parabola :
    ¬ ∃ ν : VerticalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ) parabolaSubmersion 1,
      ∀ (z : Fin 2 → ℝ) (w : Fin 1 → Fin 2 → ℝ), ν.toFun z w = w 0 1 - 2 * z 0 * w 0 0 := by
  rintro ⟨ν, hν⟩
  obtain ⟨v, hv, hne⟩ := ν.ne_zero_ker 0
  have h := LinearMap.mem_ker.mp (hv 0)
  erw [ContinuousLinearMap.coe_coe, mfderiv_parabolaSubmersion_apply] at h
  exact hne ((hν 0 v).trans h)

end Manifold.OrientationParabola

namespace Manifold.OrientationSanity

/-- The volume form `(1 + x₁² + x₂² + x₃²) · dx₁ ∧ dx₂ ∧ dx₃` on `ℝ³ = Fin 3 → ℝ`: at `x` it sends
`(v₁, v₂, v₃)` to `(1 + x₁² + x₂² + x₃²) · det(v₁, v₂, v₃)`. It is nowhere zero, of degree
`3 = dim ℝ³`, smooth and not constant. `ℝ³` has one chart, so the coordinate change in
`contMDiffOn_coord` is the identity and chart compatibility is not exercised.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
unnumbered; printed and pdf page 6 (the standard orientation whose class the term
represents; the source prints the constant form, not this weighted one) and 70 (Appendix A, the
definition of the notion, for a `d`-manifold, that this term instantiates with a nowhere-zero
form of top degree). -/
noncomputable def weightedStdForm : VolumeForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3 where
  toFun x := OrientationVolume.form 3 x
  finrank_eq := Module.finrank_fin_fun ℝ
  ne_zero x := OrientationVolume.form_ne_zero 3 x
  contMDiffOn_coord := OrientationVolume.contMDiffOn_form 3

/-- Identification: at `x` the form is `1 + x₁² + x₂² + x₃²` times the determinant of its three
arguments. -/
theorem weightedStdForm_apply (x : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) :
    weightedStdForm.toFun x v = (1 + ∑ i, x i * x i) * Matrix.det (Matrix.of v) := rfl

/-- Identification on the standard basis: the form at `x` takes the value
`1 + x₁² + x₂² + x₃²` on `(e₁, e₂, e₃)`. -/
theorem weightedStdForm_apply_basisFun (x : Fin 3 → ℝ) :
    weightedStdForm.toFun x ⇑(Pi.basisFun ℝ (Fin 3)) = 1 + ∑ i, x i * x i :=
  OrientationVolume.form_apply_basisFun 3 x

/-- Check at the term (a characterisation, not a sentence of the source): the form
represents the source's standard orientation `dx₁ ∧ dx₂ ∧ dx₃` of `ℝ³`, that is, it has the class
of `det`. -/
theorem weightedStdForm_orientation :
    (⟦weightedStdForm⟧ : FormOrientation 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3) = ⟦stdForm 3⟧ :=
  Quotient.sound fun x ↦ OrientationVolume.sameRay_form 3 x

/-- At every point the form gives the orientation of the standard basis of `ℝ³`. -/
theorem weightedStdForm_rayOfNeZero (x : Fin 3 → ℝ) :
    rayOfNeZero ℝ (weightedStdForm.toFun x) (weightedStdForm.ne_zero x) =
      (Pi.basisFun ℝ (Fin 3)).orientation :=
  ((ray_eq_iff _ _).2 (OrientationVolume.sameRay_form 3 x)).trans (stdForm_orientation 3 x)

/-- The form does not represent the reversed orientation `-det`: the two orientations of `ℝ³`
are told apart at the term. -/
theorem weightedStdForm_ne_negStdForm :
    (⟦weightedStdForm⟧ : FormOrientation 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3) ≠ ⟦negStdForm 3⟧ := by
  rw [weightedStdForm_orientation]
  exact stdForm_ne_negStdForm 3

/-- Separation from the constant volume forms on `ℝ³` (`stdForm 3`, `negStdForm 3`): the form is
no `constVolumeForm`, since it takes different values at `0` and at `e₁`. -/
theorem weightedStdForm_ne_constVolumeForm (α : (Fin 3 → ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ) (hα : α ≠ 0)
    (hn : Module.finrank ℝ (Fin 3 → ℝ) = 3) : weightedStdForm ≠ constVolumeForm α hα hn :=
  fun h ↦ OrientationVolume.form_three_ne
    ((congrFun (congrArg VolumeForm.toFun h) 0).trans
      (congrFun (congrArg VolumeForm.toFun h) (Pi.single 0 1)).symm)

end Manifold.OrientationSanity

namespace Manifold.OrientationSanity

/-- Non-instance: on `ℝ^d` a volume form and its negative define different
orientations. Fails if the relation identifies all volume forms (orientability only).
Catalogue: ht-def-orientation-of-a-manifold-4. -/
theorem formOrientation_ne_of_neg (d : ℕ) (vol vol' : VolumeForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) d)
    (h : ∀ x : Fin d → ℝ, vol'.toFun x = -vol.toFun x) :
    (⟦vol⟧ : FormOrientation 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) d) ≠ ⟦vol'⟧ := by
  intro he
  have h' : ∀ x, SameRay ℝ (vol.toFun x) (vol'.toFun x) := Quotient.exact he
  have h0 := h' 0
  rw [h 0] at h0
  exact vol.ne_zero 0 (eq_zero_of_sameRay_self_neg h0)

/-- Non-instance: `dx` is not a coorientation form of the `x`-axis
`t ↦ t e₁`, since it does not kill the tangent vector `e₁`. Fails if a coorientation form need
not kill `df(TM)`.
Catalogue: ht-def-coorientation. -/
theorem not_normalForm_tangential_xAxis :
    ¬ ∃ η : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1 : Fin 2 → ℝ)) 1,
      ∀ (p : ℝ) (w : Fin 1 → Fin 2 → ℝ), η.toFun p w = w 0 0 := by
  rintro ⟨η, hη⟩
  have := η.eq_zero_of_mem 0 (fun _ ↦ Pi.single 0 1) 0
    (LinearMap.mem_range.mpr ⟨(1 : ℝ), by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.mfderiv_eq]
      exact one_smul ℝ (Pi.single 0 1 : Fin 2 → ℝ)⟩)
  erw [hη] at this
  simp at this

/-- Rule (A.1), tangent first: on the `x`-axis, any forms with the values of `dx`,
`dy` and `det` satisfy `o(M) ∧ o*_N(M) ~ o(N)`. Fails if the normal part comes first, which
gives `-dy`.
Catalogue: ht-def-coorientation. -/
theorem isCoorientationOf_xAxis_dy
    (η : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1 : Fin 2 → ℝ)) 1)
    (ωM : VolumeForm 𝓘(ℝ) ℝ 1) (ωN : VolumeForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) 2)
    (hη : ∀ (p : ℝ) (w : Fin 1 → Fin 2 → ℝ), η.toFun p w = w 0 1)
    (hM : ∀ (p : ℝ) (v : Fin 1 → ℝ), ωM.toFun p v = v 0)
    (hN : ∀ (x : Fin 2 → ℝ) (u : Fin 2 → Fin 2 → ℝ),
      ωN.toFun x u = u 0 0 * u 1 1 - u 0 1 * u 1 0) :
    η.IsCoorientationOf ωM ωN rfl := by
  intro p
  refine ⟨1, one_pos, fun v w ↦ ?_⟩
  erw [hM, hη, hN, ContinuousLinearMap.mfderiv_eq]
  have e0 : ∀ (a b : Fin 1 → Fin 2 → ℝ), Fin.append a b (Fin.cast (rfl : 2 = 1 + 1) 0) = a 0 :=
    fun a b ↦ Fin.append_left a b 0
  have e1 : ∀ (a b : Fin 1 → Fin 2 → ℝ), Fin.append a b (Fin.cast (rfl : 2 = 1 + 1) 1) = b 0 :=
    fun a b ↦ Fin.append_right a b 0
  erw [e0, e1]
  have key : ∀ (t : ℝ) (u : Fin 2 → ℝ), t * u 1 =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1 : Fin 2 → ℝ) t 0 * u 1 -
        (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1 : Fin 2 → ℝ) t 1 * u 0 := by
    intro t u
    simp
  exact (key (v 0) (w 0)).trans (one_mul _).symm

/-- Pulling back a coorientation of the `x`-axis along `id` returns it. Fails
under an extra sign `(-1)^k`.
Catalogue: ht-def-coorientation-of-a-preimage-under-a-transversal-map. -/
theorem pullback_id_xAxis
    (η : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1 : Fin 2 → ℝ)) 1) (p : ℝ) :
    η.pullback (K := 𝓘(ℝ, Fin 2 → ℝ)) id
      ⟨(((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1 : Fin 2 → ℝ)) p, p), rfl⟩ =
      η.toFun p :=
  pullback_id η p

/-- The `x`-axis cooriented by `dy` meets the `y`-axis cooriented by `dx` in `dy ∧ dx`, which is
`-1` on `(e₁, e₂)`. Fails if the factors are wedged in the other order.
Catalogue: ht-def-coorientation-of-a-transverse-intersection-m-m. -/
theorem transverseInter_xAxis_yAxis_eq_neg_one
    (η : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1 : Fin 2 → ℝ)) 1)
    (η' : NormalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 1 1 : Fin 2 → ℝ)) 1)
    (hη : ∀ (p : ℝ) (w : Fin 1 → Fin 2 → ℝ), η.toFun p w = w 0 1)
    (hη' : ∀ (p : ℝ) (w : Fin 1 → Fin 2 → ℝ), η'.toFun p w = w 0 0) :
    η.transverseInter η' ⟨(0, 0), by simp only [map_zero]⟩
      ![Pi.single 0 1, Pi.single 1 1] = -1 := by
  refine (wedge_fin_one (η.toFun 0) (η'.toFun 0) ![Pi.single 0 1, Pi.single 1 1]).trans ?_
  erw [hη, hη', hη, hη']
  simp

/-- Base first: for `(x, y) ↦ x` with base form `dx` and fibre form `dy`, the
total-space form is `dx ∧ dy`, which is `1` on `(e₁, e₂)`. Fails if the fibre comes first.
Catalogue: ht-def-orientation-of-a-fiber-bundle-s-total-space. -/
theorem totalSpaceForm_proj_zero_eq_one (ωB : VolumeForm 𝓘(ℝ) ℝ 1)
    (ν : VerticalForm 𝓘(ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) 1)
    (hB : ∀ (x : ℝ) (v : Fin 1 → ℝ), ωB.toFun x v = v 0)
    (hν : ∀ (z : Fin 2 → ℝ) (w : Fin 1 → Fin 2 → ℝ), ν.toFun z w = w 0 1) (x : Fin 2 → ℝ) :
    ωB.totalSpaceForm (K := 𝓘(ℝ, Fin 2 → ℝ))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ν x
      ![Pi.single 0 1, Pi.single 1 1] = 1 := by
  refine (wedge_fin_one _ (ν.toFun x) ![Pi.single 0 1, Pi.single 1 1]).trans ?_
  erw [hν, hν, AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply, hB, hB]
  simp only [id_eq, ContinuousLinearMap.mfderiv_eq]
  show (Pi.single 0 1 : Fin 2 → ℝ) 0 * 1 - (Pi.single 1 1 : Fin 2 → ℝ) 0 * 0 = 1
  simp

end Manifold.OrientationSanity

namespace Manifold.OrientationSanity

/-- Example: `ℝ^d` has at least two orientations, the classes of `det` and of `-det`. -/
theorem exists_formOrientation_ne (d : ℕ) :
    ∃ a b : FormOrientation 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) d, a ≠ b :=
  ⟨⟦stdForm d⟧, ⟦negStdForm d⟧, stdForm_ne_negStdForm d⟩

/-- The relation of the source: `ω` and `f ω` with `f > 0` everywhere represent the same
orientation. -/
theorem formOrientation_mk_eq_of_pos_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (vol vol' : VolumeForm I M n) (f : M → ℝ) (hf : ∀ x, 0 < f x)
    (h : ∀ x, vol'.toFun x = f x • vol.toFun x) :
    (Quotient.mk _ vol : FormOrientation I M n) = Quotient.mk _ vol' :=
  Quotient.sound fun x ↦ by
    rw [h x]
    exact SameRay.sameRay_pos_smul_right _ (hf x)

/-- Conversely, two representatives of one orientation differ at each point by a positive
factor. -/
theorem exists_pos_smul_of_formOrientation_mk_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {n : ℕ} (vol vol' : VolumeForm I M n)
    (h : (Quotient.mk _ vol : FormOrientation I M n) = Quotient.mk _ vol') (x : M) :
    ∃ c : ℝ, 0 < c ∧ vol'.toFun x = c • vol.toFun x := by
  have h' : ∀ x, SameRay ℝ (vol.toFun x) (vol'.toFun x) := Quotient.exact h
  obtain ⟨r, hr, hx⟩ := (h' x).exists_pos_left (vol.ne_zero x) (vol'.ne_zero x)
  exact ⟨r, hr, hx.symm⟩

/-- `-dx` as a volume form on `ℝ`. -/
noncomputable def negDxLine : VolumeForm 𝓘(ℝ) ℝ 1 :=
  constVolumeForm (-dxForm) (neg_ne_zero.mpr dxForm_ne_zero) (Module.finrank_self ℝ)

/-- A `1`-form on the line is its value on `1` times `dx`. -/
theorem eq_smul_dxForm (a : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ) : a = a (fun _ ↦ 1) • dxForm := by
  refine AlternatingMap.ext fun v ↦ ?_
  have hv : v = fun i ↦ v 0 • (fun _ : Fin 1 ↦ (1 : ℝ)) i := by
    funext i
    rw [Subsingleton.elim i 0, smul_eq_mul, mul_one]
  conv_lhs => rw [hv, AlternatingMap.map_smul_univ]
  simp [dxForm, mul_comm]

/-- A `1`-form on the line that vanishes on `1` is zero. -/
theorem eq_zero_of_apply_one_eq_zero (a : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ) (h : a (fun _ ↦ 1) = 0) : a = 0 := by
  rw [eq_smul_dxForm a, h, zero_smul]

/-- A `1`-form on the line that is positive on `1` is a positive multiple of `dx`. -/
theorem sameRay_dxForm_of_pos (a : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ) (h : 0 < a fun _ ↦ 1) :
    SameRay ℝ a dxForm := by
  rw [eq_smul_dxForm a]
  exact SameRay.sameRay_pos_smul_left _ h

/-- A `1`-form on the line that is negative on `1` is a positive multiple of `-dx`. -/
theorem sameRay_neg_dxForm_of_neg (a : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ) (h : a (fun _ ↦ 1) < 0) :
    SameRay ℝ a (-dxForm) := by
  have e : a = (-(a fun _ ↦ 1)) • -dxForm := by
    rw [smul_neg, neg_smul, neg_neg]
    exact eq_smul_dxForm a
  rw [e]
  exact SameRay.sameRay_pos_smul_left _ (neg_pos.mpr h)

/-- Value: the real line has exactly two orientations, the classes of `dx` and of `-dx`: the
coefficient of a nowhere-vanishing `1`-form is continuous and never zero, so its sign is
constant. -/
theorem formOrientation_line (o : FormOrientation 𝓘(ℝ) ℝ 1) :
    o = ⟦dxLine⟧ ∨ o = ⟦negDxLine⟧ := by
  obtain ⟨vol, rfl⟩ := Quotient.exists_rep o
  have hcont : Continuous fun x : ℝ ↦ vol.toFun x fun _ ↦ (1 : ℝ) := by
    have h := vol.contMDiffOn_coord 0 fun _ ↦ (1 : ℝ)
    rw [show (chartAt ℝ (0 : ℝ)).source = Set.univ from rfl] at h
    have h2 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ vol.toFun x fun _ ↦ (1 : ℝ)) Set.univ :=
      h.congr fun y _ ↦ congrArg (vol.toFun y)
        (funext fun _ ↦ (tangentCoordChange_model (0 : ℝ) y y (1 : ℝ)).symm)
    exact continuousOn_univ.mp h2.continuousOn
  have hne : ∀ x : ℝ, vol.toFun x (fun _ ↦ (1 : ℝ)) ≠ 0 := fun x h0 ↦
    vol.ne_zero x (eq_zero_of_apply_one_eq_zero (vol.toFun x) h0)
  have hsign : ∀ x y : ℝ, vol.toFun x (fun _ ↦ (1 : ℝ)) < 0 →
      0 < vol.toFun y (fun _ ↦ (1 : ℝ)) → False := fun x y hx hy ↦ by
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨x, hx.le⟩ ⟨y, hy.le⟩
    exact hne c hc
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · refine Or.inr (Quotient.sound fun x ↦ ?_)
    have hx : vol.toFun x (fun _ ↦ (1 : ℝ)) < 0 :=
      lt_of_le_of_ne (not_lt.mp fun h ↦ hsign 0 x h0 h) (hne x)
    exact sameRay_neg_dxForm_of_neg (vol.toFun x) hx
  · refine Or.inl (Quotient.sound fun x ↦ ?_)
    have hx : 0 < vol.toFun x (fun _ ↦ (1 : ℝ)) :=
      lt_of_le_of_ne (not_lt.mp fun h ↦ hsign x 0 h h0) (hne x).symm
    exact sameRay_dxForm_of_pos (vol.toFun x) hx

/-- The two orientations of the line are different. -/
theorem dxLine_ne_negDxLine : (⟦dxLine⟧ : FormOrientation 𝓘(ℝ) ℝ 1) ≠ ⟦negDxLine⟧ := fun h ↦ by
  have h' : ∀ x, SameRay ℝ (dxLine.toFun x) (negDxLine.toFun x) := Quotient.exact h
  obtain ⟨r₁, r₂, h₁, h₂, h0⟩ :=
    (h' 0).exists_pos (dxLine.ne_zero 0) (negDxLine.ne_zero 0)
  have key : r₁ • dxForm = r₂ • -dxForm := h0
  have := congrArg (fun a ↦ a fun _ ↦ (1 : ℝ)) key
  simp only [dxForm, AlternatingMap.smul_apply, AlternatingMap.neg_apply,
    AlternatingMap.ofSubsingleton_apply_apply, LinearMap.id_coe, id_eq, smul_eq_mul] at this
  linarith

end Manifold.OrientationSanity

namespace Manifold.OrientationSanity

section SmoothRatio

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The coefficient of a volume form against a frame `v` carried along the chart around
`x₀` is smooth at `x₀`. -/
theorem contMDiffAt_coord (vol : VolumeForm I M n) (x₀ : M) (v : Fin n → E) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ vol.toFun x fun i ↦ tangentCoordChange I x₀ x x (v i)) x₀ :=
  (vol.contMDiffOn_coord x₀ v).contMDiffAt
    ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))

/-- At the centre of the chart the carried frame is the frame itself. -/
theorem coord_self (vol : VolumeForm I M n) (x₀ : M) (v : Fin n → E) :
    (vol.toFun x₀ fun i ↦ tangentCoordChange I x₀ x₀ x₀ (v i)) = vol.toFun x₀ v :=
  congrArg (vol.toFun x₀) (funext fun _ ↦ tangentCoordChange_self (mem_extChartAt_source x₀))

/-- The relation of the source, with its smoothness: two representatives of one orientation
differ by a smooth, everywhere positive function. Near a point `x₀` this function is the quotient
of the coefficients of the two forms against a frame on which the first does not vanish. -/
theorem exists_contMDiff_pos_smul_of_formOrientation_mk_eq (vol vol' : VolumeForm I M n)
    (h : (Quotient.mk _ vol : FormOrientation I M n) = Quotient.mk _ vol') :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
      ∀ x, vol'.toFun x = f x • vol.toFun x := by
  choose f hf hfx using exists_pos_smul_of_formOrientation_mk_eq vol vol' h
  refine ⟨f, fun x₀ ↦ ?_, hf, hfx⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n → E, vol.toFun x₀ v ≠ 0 := by
    by_contra hcon
    exact vol.ne_zero x₀ (AlternatingMap.ext fun v ↦ not_not.mp fun hv ↦ hcon ⟨v, hv⟩)
  have hg₀ : (vol.toFun x₀ fun i ↦ tangentCoordChange I x₀ x₀ x₀ (v i)) ≠ 0 := by
    rw [coord_self]
    exact hv
  have hgc := contMDiffAt_coord vol x₀ v
  have hgc' := contMDiffAt_coord vol' x₀ v
  have hev := hgc.continuousAt.eventually_ne hg₀
  have hmul : ∀ x, (vol'.toFun x fun i ↦ tangentCoordChange I x₀ x x (v i)) =
      f x * vol.toFun x fun i ↦ tangentCoordChange I x₀ x x (v i) := fun x ↦ by
    rw [hfx x]
    rfl
  refine (hgc'.div₀ hgc hg₀).congr_of_eventuallyEq ?_
  filter_upwards [hev] with x hx
  show f x = (vol'.toFun x fun i ↦ tangentCoordChange I x₀ x x (v i)) /
    vol.toFun x fun i ↦ tangentCoordChange I x₀ x x (v i)
  rw [hmul x, mul_div_cancel_right₀ _ hx]

/-- `f ω` for a smooth nowhere-vanishing function `f`, again a volume form. -/
noncomputable def smulVolumeForm (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (vol : VolumeForm I M n) : VolumeForm I M n where
  toFun x := f x • vol.toFun x
  finrank_eq := vol.finrank_eq
  ne_zero x := smul_ne_zero (hf0 x) (vol.ne_zero x)
  contMDiffOn_coord x₀ v :=
    (hf.contMDiffOn.mul (vol.contMDiffOn_coord x₀ v)).congr fun _ _ ↦ rfl

/-- The value of `f ω` at a point. -/
theorem smulVolumeForm_toFun (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x, f x ≠ 0)
    (vol : VolumeForm I M n) (x : M) :
    (smulVolumeForm f hf hf0 vol).toFun x = f x • vol.toFun x := rfl

/-- The orientations of the source are exactly the classes of its relation: `ω` and `ω'`
represent one orientation if and only if `ω' = f ω` for a smooth function `f > 0`. -/
theorem formOrientation_mk_eq_iff (vol vol' : VolumeForm I M n) :
    (Quotient.mk _ vol : FormOrientation I M n) = Quotient.mk _ vol' ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧
        ∀ x, vol'.toFun x = f x • vol.toFun x :=
  ⟨exists_contMDiff_pos_smul_of_formOrientation_mk_eq vol vol', fun ⟨f, _, hf, h⟩ ↦
    formOrientation_mk_eq_of_pos_smul vol vol' f hf h⟩

/-- Every smooth positive multiple `f ω` of a volume form is a volume form of the same
orientation. -/
theorem formOrientation_mk_smul_of_pos (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hpos : ∀ x, 0 < f x) (vol : VolumeForm I M n) :
    (Quotient.mk _ (smulVolumeForm f hf (fun x ↦ (hpos x).ne') vol) : FormOrientation I M n) =
      Quotient.mk _ vol :=
  (formOrientation_mk_eq_of_pos_smul vol _ f hpos fun _ ↦ rfl).symm

/-- On a nonempty manifold a smooth negative multiple `f ω` has another orientation than `ω`; in
particular `-ω` and `ω` never represent one orientation. -/
theorem formOrientation_mk_smul_ne_of_neg [Nonempty M] (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hneg : ∀ x, f x < 0) (vol : VolumeForm I M n) :
    (Quotient.mk _ (smulVolumeForm f hf (fun x ↦ (hneg x).ne) vol) : FormOrientation I M n) ≠
      Quotient.mk _ vol := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨c, hc, hx⟩ := exists_pos_smul_of_formOrientation_mk_eq _ _ h x
  rw [smulVolumeForm_toFun, smul_smul] at hx
  have h1 : (1 : ℝ) • vol.toFun x = (c * f x) • vol.toFun x := by rw [one_smul]; exact hx
  have h2 := smul_left_injective ℝ (vol.ne_zero x) h1
  nlinarith [hneg x]

/-- Value: `2 dx` and `dx` represent the same orientation of the line; a single form is not an
orientation. -/
theorem formOrientation_mk_two_smul_dxForm :
    (Quotient.mk _ (constVolumeForm ((2 : ℝ) • dxForm)
      (smul_ne_zero two_ne_zero dxForm_ne_zero) (Module.finrank_self ℝ)) :
        FormOrientation 𝓘(ℝ) ℝ 1) = Quotient.mk _ dxLine :=
  (formOrientation_mk_eq_of_pos_smul dxLine _ (fun _ ↦ 2) (fun _ ↦ two_pos) fun _ ↦ rfl).symm

end SmoothRatio

section Torus

/-- The determinant in the coordinates of `ℝᵈ`, a nonzero form of top degree. -/
noncomputable def euclideanDet (d : ℕ) : EuclideanSpace ℝ (Fin d) [⋀^Fin d]→ₗ[ℝ] ℝ :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det

/-- The standard volume form of the flat torus `ℝᵈ / ℤᵈ`, which is the circle for
`d = 1`: the determinant in the coordinates of `ℝᵈ`. The torus is compact and no single chart
covers it; the form is well defined because the changes of coordinates are translations. -/
noncomputable def torusForm (d : ℕ) : VolumeForm (𝓡 d) (FlatTorus d) d where
  toFun _ := euclideanDet d
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero _ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det_ne_zero
  contMDiffOn_coord x₀ v := (contMDiffOn_const (c := euclideanDet d v)).congr fun x hx ↦
    congrArg (euclideanDet d) (funext fun i ↦ by
      rw [FlatTorus.tangentCoordChange_eq_id (by rwa [extChartAt_source])
        (mem_extChartAt_source x)]
      rfl)

/-- Example on a compact manifold: the standard volume form of the flat torus takes the value
`1` on the standard frame at every point. -/
theorem torusForm_basisFun (d : ℕ) (q : FlatTorus d) :
    (torusForm d).toFun q (fun i ↦ EuclideanSpace.basisFun (Fin d) ℝ i) = 1 :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det_self

/-- Example on a compact manifold: the flat torus, in particular the circle `ℝ / ℤ`, has two
different orientations, the classes of its standard volume form and of the reversed form. -/
theorem torusForm_ne_neg (d : ℕ) :
    (Quotient.mk _ (smulVolumeForm (fun _ ↦ (-1 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
      (torusForm d)) : FormOrientation (𝓡 d) (FlatTorus d) d) ≠ Quotient.mk _ (torusForm d) :=
  haveI : Nonempty (FlatTorus d) := ⟨FlatTorus.proj 0⟩
  formOrientation_mk_smul_ne_of_neg _ _ (fun _ ↦ by norm_num) (torusForm d)

end Torus

section FlipLine

/-- `dx` takes the value `v 0` on the frame `v`. -/
theorem dxForm_apply (v : Fin 1 → ℝ) : dxForm v = v 0 := rfl

/-- The `1`-form `dx` of the line in the two charts of `FlipLine`, the line whose
preferred chart is the identity around the points `x ≥ 0` and `x ↦ -x` around the points `x < 0`:
the coefficient of the form is `1` in the first chart and `-1` in the second. -/
noncomputable def flipDx : VolumeForm 𝓘(ℝ) FlipLine 1 where
  toFun x := if 0 ≤ x.coord then dxForm else -dxForm
  finrank_eq := Module.finrank_self ℝ
  ne_zero x := by
    by_cases h : 0 ≤ x.coord
    · exact ne_of_eq_of_ne (if_pos h) dxForm_ne_zero
    · exact ne_of_eq_of_ne (if_neg h) (neg_ne_zero.mpr dxForm_ne_zero)
  contMDiffOn_coord x₀ v :=
    (contMDiffOn_const (c := if 0 ≤ x₀.coord then v 0 else -v 0)).congr fun x _ ↦ by
      simp only [FlipLine.tangentCoordChange_apply]
      by_cases hx : 0 ≤ x.coord <;> by_cases hx₀ : 0 ≤ x₀.coord <;>
        simp only [hx, hx₀, ↓reduceIte, iff_true, iff_false, not_true_eq_false]
      · rfl
      · rfl
      · exact neg_neg (v 0)
      · rfl

/-- Example with a reversing change of charts: on `FlipLine` the form `flipDx` is a volume form
although its chart coefficient jumps from `-1` to `1` at the origin. Carried along one preferred
chart by the tangent coordinate change, its coefficient is constant. -/
theorem flipDx_coord (x₀ x : FlipLine) :
    (flipDx.toFun x fun _ ↦ tangentCoordChange 𝓘(ℝ) x₀ x x (1 : ℝ)) =
      if 0 ≤ x₀.coord then 1 else -1 := by
  simp only [FlipLine.tangentCoordChange_apply, flipDx]
  by_cases hx : 0 ≤ x.coord <;> by_cases hx₀ : 0 ≤ x₀.coord <;>
    simp only [hx, hx₀, ↓reduceIte, iff_true, iff_false, not_true_eq_false]
  · rfl
  · rfl
  · exact neg_neg (1 : ℝ)
  · rfl

/-- Non-example with a reversing change of charts: the family with the same chart coefficient
`dx` at every point of `FlipLine` is not a volume form. Carried along the preferred chart at the
origin its coefficient jumps from `-1` to `1`, against the smoothness clause of `VolumeForm`,
which compares the tangent coordinates of different charts. -/
theorem not_volumeForm_flipLine_const :
    ¬ ∃ vol : VolumeForm 𝓘(ℝ) FlipLine 1, ∀ x, vol.toFun x = dxForm := by
  rintro ⟨vol, hvol⟩
  have h := (vol.contMDiffOn_coord (FlipLine.mk 0) fun _ ↦ (1 : ℝ)).continuousOn
  rw [FlipLine.chartAt_source, continuousOn_univ] at h
  have hval : ∀ x : FlipLine, (vol.toFun x fun _ ↦
      tangentCoordChange 𝓘(ℝ) (FlipLine.mk 0) x x (1 : ℝ)) =
        if 0 ≤ x.coord then 1 else -1 := fun x ↦ by
    rw [hvol x]
    simp only [FlipLine.tangentCoordChange_apply, FlipLine.coord_mk, le_refl, true_iff]
    by_cases hx : 0 ≤ x.coord <;> simp only [hx, ↓reduceIte] <;> rfl
  have h' : Continuous fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else -1 := h.congr hval
  obtain ⟨c, hc⟩ : (0 : ℝ) ∈ Set.range fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else -1 :=
    mem_range_of_exists_le_of_exists_ge h' ⟨-1, by norm_num⟩ ⟨0, by norm_num⟩
  by_cases h0 : 0 ≤ c <;> simp [h0] at hc

/-- On `FlipLine`, too, reversing the form reverses the orientation. -/
theorem flipDx_ne_neg :
    (Quotient.mk _ (smulVolumeForm (fun _ ↦ (-1 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
      flipDx) : FormOrientation 𝓘(ℝ) FlipLine 1) ≠ Quotient.mk _ flipDx :=
  haveI : Nonempty FlipLine := ⟨FlipLine.mk 0⟩
  formOrientation_mk_smul_ne_of_neg _ _ (fun _ ↦ by norm_num) flipDx

end FlipLine

end Manifold.OrientationSanity

namespace Manifold.OrientationSanity

/-- Non-example (smoothness): `(1 + |x|) dx` is continuous and nowhere zero on the line but not
differentiable at `0`, so it is not a volume form. -/
theorem not_volumeForm_one_add_abs_dx :
    ¬ ∃ vol : VolumeForm 𝓘(ℝ) ℝ 1, ∀ (x : ℝ) (v : Fin 1 → ℝ), vol.toFun x v = (1 + |x|) * v 0 := by
  rintro ⟨vol, hvol⟩
  have h := vol.contMDiffOn_coord 0 fun _ ↦ (1 : ℝ)
  rw [show (chartAt ℝ (0 : ℝ)).source = Set.univ from rfl] at h
  have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ ↦ 1 + |x|) :=
    contMDiffOn_univ.1 (h.congr fun y _ ↦ by
      rw [show (fun i : Fin 1 ↦ tangentCoordChange 𝓘(ℝ) (0 : ℝ) y y ((fun _ ↦ (1 : ℝ)) i)) =
        fun _ ↦ (1 : ℝ) from funext fun _ ↦ tangentCoordChange_model (0 : ℝ) y y (1 : ℝ), hvol,
        mul_one])
  have h3 : DifferentiableAt ℝ (fun x : ℝ ↦ 1 + |x|) 0 :=
    (h2.contDiff.differentiable (by simp)).differentiableAt
  have h4 : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
    have := h3.sub_const 1
    simpa using this
  exact not_differentiableAt_abs_zero h4

end Manifold.OrientationSanity

namespace Manifold.OrientationSanity

section ScaleLine

/-- The `1`-form `dx` of the line in the two charts of `ScaleLine`, the line whose
preferred chart is the identity around the points `x ≥ 0` and `x ↦ 2 x` around the points
`x < 0`: the coefficient of the form is `1` in the first chart and `1 / 2` in the second. -/
noncomputable def scaleDx : VolumeForm 𝓘(ℝ) ScaleLine 1 where
  toFun x := if 0 ≤ x.coord then dxForm else (2⁻¹ : ℝ) • dxForm
  finrank_eq := Module.finrank_self ℝ
  ne_zero x := by
    by_cases h : 0 ≤ x.coord
    · exact ne_of_eq_of_ne (if_pos h) dxForm_ne_zero
    · exact ne_of_eq_of_ne (if_neg h) (smul_ne_zero (by norm_num) dxForm_ne_zero)
  contMDiffOn_coord x₀ v :=
    (contMDiffOn_const (c := if 0 ≤ x₀.coord then v 0 else 2⁻¹ * v 0)).congr fun x _ ↦ by
      simp only [ScaleLine.tangentCoordChange_apply]
      by_cases hx : 0 ≤ x.coord <;> by_cases hx₀ : 0 ≤ x₀.coord <;>
        simp only [hx, hx₀, ↓reduceIte]
      · rfl
      · rfl
      · exact inv_mul_cancel_left₀ two_ne_zero (v 0)
      · rfl

/-- Example with a change of charts that is not its own inverse: on `ScaleLine` the form
`scaleDx`, with chart coefficients `1` and `1 / 2`, is a volume form. Carried along one preferred
chart by the tangent coordinate change, its coefficient is constant. -/
theorem scaleDx_coord (x₀ x : ScaleLine) :
    (scaleDx.toFun x fun _ ↦ tangentCoordChange 𝓘(ℝ) x₀ x x (1 : ℝ)) =
      if 0 ≤ x₀.coord then 1 else 2⁻¹ := by
  simp only [ScaleLine.tangentCoordChange_apply, scaleDx]
  by_cases hx : 0 ≤ x.coord <;> by_cases hx₀ : 0 ≤ x₀.coord <;>
    simp only [hx, hx₀, ↓reduceIte]
  · rfl
  · exact mul_one (2⁻¹ : ℝ)
  · exact inv_mul_cancel_left₀ two_ne_zero (1 : ℝ)
  · exact mul_one (2⁻¹ : ℝ)

/-- Non-example fixing the direction of the change of coordinates: the family with the chart
coefficients `1` around the points `x ≥ 0` and `2` around the points `x < 0` of `ScaleLine`, the
inverse of the factor of `scaleDx`, is not a volume form. The frame of the chart at `x₀` is
carried to the tangent coordinates at `x`, where the form is evaluated: along the chart at the
origin this coefficient jumps from `4` to `1`. With the change taken in the other direction it
would be constant. -/
theorem not_volumeForm_scaleLine_inv :
    ¬ ∃ vol : VolumeForm 𝓘(ℝ) ScaleLine 1,
      ∀ x, vol.toFun x = if 0 ≤ x.coord then dxForm else (2 : ℝ) • dxForm := by
  rintro ⟨vol, hvol⟩
  have h := (vol.contMDiffOn_coord (ScaleLine.mk 0) fun _ ↦ (1 : ℝ)).continuousOn
  rw [ScaleLine.chartAt_source, continuousOn_univ] at h
  have hval : ∀ x : ScaleLine, (vol.toFun x fun _ ↦
      tangentCoordChange 𝓘(ℝ) (ScaleLine.mk 0) x x (1 : ℝ)) =
        if 0 ≤ x.coord then 1 else 4 := fun x ↦ by
    rw [hvol x]
    simp only [ScaleLine.tangentCoordChange_apply, ScaleLine.coord_mk, le_refl, ↓reduceIte]
    by_cases hx : 0 ≤ x.coord <;> simp only [hx, ↓reduceIte]
    · rfl
    · show (2 : ℝ) * (2 * 1) = 4
      norm_num
  have h' : Continuous fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else 4 := h.congr hval
  obtain ⟨c, hc⟩ : (2 : ℝ) ∈ Set.range fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else 4 :=
    mem_range_of_exists_le_of_exists_ge h' ⟨0, by norm_num⟩ ⟨-1, by norm_num⟩
  by_cases h0 : 0 ≤ c <;> simp [h0] at hc

end ScaleLine

end Manifold.OrientationSanity

namespace Manifold.OrientationSanity

section TwoOrientations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- Value: a connected manifold with a volume form `ω` has exactly two orientations, the classes
of `ω` and of `-ω`, which differ by `formOrientation_mk_smul_ne_of_neg`. Two volume forms are
positive multiples of each other at every point or negative multiples at every point, since
their coefficients in a chart are continuous and never zero. -/
theorem formOrientation_eq_or_eq_neg [PreconnectedSpace M] (vol : VolumeForm I M n)
    (o : FormOrientation I M n) :
    o = Quotient.mk _ vol ∨ o = Quotient.mk _
      (smulVolumeForm (fun _ ↦ (-1 : ℝ)) contMDiff_const (fun _ ↦ by norm_num) vol) := by
  obtain ⟨vol', rfl⟩ := Quotient.exists_rep o
  rcases CircleVolume.forall_sameRay_or_forall_sameRay_neg vol'.finrank_eq vol'.ne_zero
    vol.ne_zero (fun x₀ v ↦ (vol'.contMDiffOn_coord x₀ v).continuousOn)
    (fun x₀ v ↦ (vol.contMDiffOn_coord x₀ v).continuousOn) with h | h
  · exact Or.inl (Quotient.sound h)
  · refine Or.inr (Quotient.sound fun x ↦ ?_)
    have hx : (-1 : ℝ) • vol.toFun x = -vol.toFun x :=
      AlternatingMap.ext fun v ↦ neg_one_mul (vol.toFun x v)
    show SameRay ℝ (vol'.toFun x) ((-1 : ℝ) • vol.toFun x)
    rw [hx]
    exact h x

end TwoOrientations

section Circle

open Metric
open scoped EuclideanSpace

/-- The angular form `x dy - y dx` as a volume form on the unit circle of the Euclidean
plane, a manifold with the stereographic charts of Mathlib, whose changes of tangent coordinates
are not constant; `dx` and `dy` are the differentials of the two coordinate functions of the
circle (`circleForm_apply`). -/
noncomputable def circleForm : VolumeForm (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 where
  toFun := CircleVolume.angularForm
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero := CircleVolume.angularForm_ne_zero
  contMDiffOn_coord := CircleVolume.contMDiffOn_angularForm

/-- Identification: at the point `p = (x, y)` of the circle the form is `x dy - y dx`. -/
theorem circleForm_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : Fin 1 → TangentSpace (𝓡 1) p) :
    circleForm.toFun p v =
      (p : EuclideanSpace ℝ (Fin 2)) 0 *
          mvfderiv (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            (q : EuclideanSpace ℝ (Fin 2)) 1) p (v 0) -
        (p : EuclideanSpace ℝ (Fin 2)) 1 *
          mvfderiv (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            (q : EuclideanSpace ℝ (Fin 2)) 0) p (v 0) :=
  CircleVolume.angularForm_apply p v

/-- Value: at every point `p = (x, y)` of the circle there is a tangent vector `w` with
`dx w = -y` and `dy w = x`, the unit tangent in the counterclockwise direction, and the form
`x dy - y dx` takes the value `1` on it. -/
theorem circleForm_apply_tangent (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ w : TangentSpace (𝓡 1) p,
      mvfderiv (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 2)) 0) p w = -(p : EuclideanSpace ℝ (Fin 2)) 1 ∧
      mvfderiv (𝓡 1) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (q : EuclideanSpace ℝ (Fin 2)) 1) p w = (p : EuclideanSpace ℝ (Fin 2)) 0 ∧
      circleForm.toFun p (fun _ ↦ w) = 1 := by
  obtain ⟨w, h0, h1⟩ := CircleVolume.exists_tangent p
  refine ⟨w, h0, h1, ?_⟩
  have h := CircleVolume.angularForm_apply p fun _ ↦ w
  rw [h1, h0] at h
  exact h.trans (by linarith [CircleVolume.coord_sq_add_coord_sq p])

/-- Value: the circle has exactly two orientations, the classes of `x dy - y dx` and of its
negative, and they are different. -/
theorem formOrientation_circle
    (o : FormOrientation (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1) :
    (o = Quotient.mk _ circleForm ∨ o = Quotient.mk _
        (smulVolumeForm (fun _ ↦ (-1 : ℝ)) contMDiff_const (fun _ ↦ by norm_num) circleForm)) ∧
      (Quotient.mk _ (smulVolumeForm (fun _ ↦ (-1 : ℝ)) contMDiff_const (fun _ ↦ by norm_num)
          circleForm) : FormOrientation (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 1) ≠
        Quotient.mk _ circleForm :=
  haveI := CircleVolume.connectedSpace_circle
  ⟨formOrientation_eq_or_eq_neg _ o,
    formOrientation_mk_smul_ne_of_neg _ _ (fun _ ↦ by norm_num) circleForm⟩

end Circle

end Manifold.OrientationSanity
