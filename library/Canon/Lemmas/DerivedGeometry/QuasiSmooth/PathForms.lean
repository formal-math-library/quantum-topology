import Canon.DerivedGeometry.DG.Quotient
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KernelForms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan

/-!
# Paths in a commutative dg algebra

`S ⊗ Ω(Δ¹)` has two evaluations at the endpoints, the constants, the coordinate `t` and
`τ = dt`. The elements that vanish at the start and are killed by a map `π ⊗ 1` form an acyclic
complex; hence a cycle that also vanishes at the end is the differential of such an element
plus `a τ` for a cycle `a` killed by `π`.

## Main results

* `DerivedGeometry.PathForms.exists_primitive_of_start`: the acyclicity;
* `DerivedGeometry.PathForms.exists_boundary_add_tau`: cycles vanishing at both ends.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat
open scoped TensorProduct

namespace DerivedGeometry.PathForms

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k) {T : CommDGAlgCat.{u} k}

/-- The algebra `S ⊗ Ω(Δ¹)` of paths in `S`. -/
noncomputable abbrev obj : CommDGAlgCat.{u} k :=
  tensor S (PolynomialForm.dgAlgebra k 1)

theorem vertexValue_eq_zero_of_deg {a : ℤ} (v : Fin 2) {x : PolynomialForm k 1}
    (hx : x ∈ PolynomialForm.deg k 1 a) (ha : a ≠ 0) : PolynomialForm.vertexValue v x = 0 := by
  rcases (PolynomialForm.mem_deg_iff).1 hx with h | ⟨i, hi, hform⟩
  · rw [h, map_zero]
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp [hi] at ha)
  have hle : (LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)
      (M := Fin 1 → MvPolynomial (Fin 1) k))) ^ (i + 1) ≤
        LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := MvPolynomial (Fin 1) k)
          (M := Fin 1 → MvPolynomial (Fin 1) k)).toLinearMap := by
    rw [pow_succ, Submodule.mul_le]
    rintro p - q ⟨w, rfl⟩
    simp [ExteriorAlgebra.algebraMapInv]
  have key : ExteriorAlgebra.algebraMapInv x = 0 := hle hform
  simp [PolynomialForm.vertexValue, key]

/-- The value at a vertex, as a map of dg algebras from the forms to `S`. -/
noncomputable def vertexHom (v : Fin 2) : PolynomialForm.dgAlgebra k 1 ⟶ S :=
  ObjectProperty.homMk
    { toAlgHom := (Algebra.ofId k S.obj.carrier).comp (PolynomialForm.vertexValue v)
      map_mem := fun {a x} hx => by
        change algebraMap k S.obj.carrier (PolynomialForm.vertexValue v x) ∈ S.obj.deg a
        rcases eq_or_ne a 0 with rfl | ha
        · rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ (SetLike.one_mem_graded S.obj.deg)
        · erw [vertexValue_eq_zero_of_deg v hx ha]
          rw [map_zero]
          exact zero_mem _
      map_d := fun x => by
        change algebraMap k S.obj.carrier (PolynomialForm.vertexValue v (PolynomialForm.d x)) =
          S.obj.d (algebraMap k S.obj.carrier (PolynomialForm.vertexValue v x))
        erw [PolynomialForm.vertexValue_d]
        rw [map_zero, Algebra.algebraMap_eq_smul_one, map_smul, DGAlgCat.d_unit, smul_zero] }

/-- Evaluation of a path at a vertex. -/
noncomputable def eval (v : Fin 2) : obj S ⟶ S :=
  tensorDesc (𝟙 S) (vertexHom S v)

/-- Forms with coefficients in `S`, as paths. -/
noncomputable def ofTensor : S.obj.carrier ⊗[k] PolynomialForm k 1 ≃ₗ[k] (obj S).obj.carrier :=
  GradedTensorProduct.of k S.obj.deg (PolynomialForm.dgAlgebra k 1).obj.deg

/-- The path `a ⊗ w`. -/
noncomputable def pure (a : S.obj.carrier) (w : PolynomialForm k 1) : (obj S).obj.carrier :=
  ofTensor S (a ⊗ₜ[k] w)

/-- The constant paths. -/
noncomputable abbrev const : S ⟶ obj S :=
  tensorLeft S (PolynomialForm.dgAlgebra k 1)

/-- The coordinate `t` of the interval. -/
noncomputable def coord : (obj S).obj.carrier :=
  pure S 1 (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0))

/-- The differential `τ = dt` of the coordinate. -/
noncomputable def tau : (obj S).obj.carrier :=
  pure S 1 (PolynomialForm.dt 0)

variable {S}

/-- The map of paths induced by a map. -/
noncomputable abbrev map (f : S ⟶ T) : obj S ⟶ obj T :=
  tensorMap f (𝟙 _)

theorem eval_pure (v : Fin 2) (a : S.obj.carrier) (w : PolynomialForm k 1) :
    (eval S v).hom.toAlgHom (pure S a w) =
      a * algebraMap k S.obj.carrier (PolynomialForm.vertexValue v w) :=
  tensorDescAlgHom_tm (𝟙 S) (vertexHom S v) a w

theorem map_pure (f : S ⟶ T) (a : S.obj.carrier) (w : PolynomialForm k 1) :
    (map f).hom.toAlgHom (pure S a w) = pure T (f.hom.toAlgHom a) w :=
  tensorMapLinear_tm f (𝟙 (PolynomialForm.dgAlgebra k 1)) a w

theorem const_apply (a : S.obj.carrier) : (const S).hom.toAlgHom a = pure S a 1 := rfl

theorem eval_const (v : Fin 2) (a : S.obj.carrier) :
    (eval S v).hom.toAlgHom ((const S).hom.toAlgHom a) = a := by
  rw [const_apply, eval_pure, map_one, map_one, mul_one]

theorem map_const (f : S ⟶ T) (a : S.obj.carrier) :
    (map f).hom.toAlgHom ((const S).hom.toAlgHom a) =
      (const T).hom.toAlgHom (f.hom.toAlgHom a) :=
  map_pure f a 1

theorem coord_mem : coord S ∈ (obj S).obj.deg 0 := by
  have h : algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0) ∈
      PolynomialForm.deg k 1 (-((0 : ℕ) : ℤ)) := by
    rw [PolynomialForm.deg_neg]
    exact Submodule.algebraMap_mem _
  have h' := tm_mem (A := S) (B := PolynomialForm.dgAlgebra k 1) (j := -((0 : ℕ) : ℤ))
    (SetLike.one_mem_graded S.obj.deg) h
  rw [Nat.cast_zero, neg_zero, add_zero] at h'
  exact h'

theorem dt_mem : (PolynomialForm.dt 0 : PolynomialForm k 1) ∈ PolynomialForm.deg k 1 (-1) := by
  have h := PolynomialForm.deg_neg (k := k) (m := 1) 1
  rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by simp, h]
  show PolynomialForm.dt 0 ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin 1) k)) ^ 1
  rw [pow_one]
  exact ⟨_, rfl⟩

theorem tau_mem : tau S ∈ (obj S).obj.deg (-1) := by
  have h := tm_mem (A := S) (B := PolynomialForm.dgAlgebra k 1) (j := -1)
    (SetLike.one_mem_graded S.obj.deg) dt_mem
  rw [zero_add] at h
  exact h

theorem d_coord : (obj S).obj.d (coord S) = tau S := by
  have h := tensorD_tm (B := PolynomialForm.dgAlgebra k 1)
    (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0))
    (SetLike.one_mem_graded S.obj.deg)
  erw [DGAlgCat.d_unit, zero_tm, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] at h
  rw [tau, PolynomialForm.dt_eq_d]
  exact h

theorem d_tau : (obj S).obj.d (tau S) = 0 := by
  rw [← d_coord, (obj S).obj.d_d]

theorem tau_mul_tau : tau S * tau S = 0 := by
  refine (tm_mul (B := PolynomialForm.dgAlgebra k 1) (1 : S.obj.carrier) _ dt_mem
    (SetLike.one_mem_graded S.obj.deg)).trans ?_
  erw [show (PolynomialForm.dt 0 : PolynomialForm k 1) * PolynomialForm.dt 0 = 0 from
    ExteriorAlgebra.ι_sq_zero _, tm_zero, smul_zero]
  rfl

theorem eval_coord (v : Fin 2) : (eval S v).hom.toAlgHom (coord S) = if v = 1 then 1 else 0 := by
  rw [coord, eval_pure]
  have h : PolynomialForm.vertexValue v (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)
      (MvPolynomial.X 0)) = if v = 1 then (1 : k) else 0 := by
    simp [PolynomialForm.vertexValue, eq_comm]
  rw [h]
  split <;> simp

theorem eval_tau (v : Fin 2) : (eval S v).hom.toAlgHom (tau S) = 0 := by
  rw [← d_coord, (eval S v).hom.map_d, eval_coord]
  split
  · exact DGAlgCat.d_unit _
  · exact map_zero _

theorem map_coord (f : S ⟶ T) : (map f).hom.toAlgHom (coord S) = coord T := by
  rw [coord, map_pure, map_one]
  rfl

theorem map_tau (f : S ⟶ T) : (map f).hom.toAlgHom (tau S) = tau T := by
  rw [tau, map_pure, map_one]
  rfl

/-- The value at the start of a contraction to the start vanishes. -/
theorem eval_contraction (x : S.obj.carrier ⊗[k] PolynomialForm k 1) :
    (eval S 0).hom.toAlgHom
      (ofTensor S (PolynomialForm.tensorContraction (degreeSign S) 0 x)) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a w =>
    rw [PolynomialForm.tensorContraction_tmul]
    show (eval S 0).hom.toAlgHom (pure S _ _) = 0
    rw [eval_pure]
    suffices h : PolynomialForm.vertexValue 0 (PolynomialForm.contraction (0 : Fin 2) w) = 0 by
      rw [h, map_zero, mul_zero]
    induction w using PolynomialForm.induction' with
    | hmap q => simp [PolynomialForm.contraction_algebraMap]
    | hdt i =>
      rw [PolynomialForm.contraction_dt]
      simp [PolynomialForm.vertexValue, PolynomialForm.centred]
    | hmul a b ha hb => simp [PolynomialForm.contraction_mul, ha, hb]
    | hadd a b ha hb => simp [ha, hb]

/-- Evaluation is natural. -/
theorem eval_map (f : S ⟶ T) (v : Fin 2) (y : (obj S).obj.carrier) :
    (eval T v).hom.toAlgHom ((map f).hom.toAlgHom y) =
      f.hom.toAlgHom ((eval S v).hom.toAlgHom y) := by
  have h : map f ≫ eval T v = eval S v ≫ f := by
    refine tensor_hom_ext ?_ ?_
    · refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b => ?_))
      show (eval T v).hom.toAlgHom ((map f).hom.toAlgHom (pure S b 1)) =
        f.hom.toAlgHom ((eval S v).hom.toAlgHom (pure S b 1))
      rw [map_pure, eval_pure, eval_pure]
      simp
    · refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext
        (AlgHom.ext fun (w : PolynomialForm k 1) => ?_))
      show (eval T v).hom.toAlgHom ((map f).hom.toAlgHom (pure S 1 w)) =
        f.hom.toAlgHom ((eval S v).hom.toAlgHom (pure S 1 w))
      rw [map_pure, eval_pure, eval_pure, map_mul, map_one, AlgHom.commutes]
  exact congrArg (fun g : obj S ⟶ T => g.hom.toAlgHom y) h

variable [Algebra ℚ k]

/-- **Acyclicity.** A cycle of paths that starts at zero and that `π ⊗ 1` kills is the
differential of such a path. -/
theorem exists_primitive_of_start (π : S ⟶ T) {m : ℤ} {x : (obj S).obj.carrier}
    (hx : x ∈ (obj S).obj.deg m) (hπ : (map π).hom.toAlgHom x = 0)
    (h₀ : (eval S 0).hom.toAlgHom x = 0) (hdx : (obj S).obj.d x = 0) :
    ∃ y ∈ (obj S).obj.deg (m + 1), (map π).hom.toAlgHom y = 0 ∧
      (eval S 0).hom.toAlgHom y = 0 ∧ (obj S).obj.d y = x := by
  let e := ofTensor S
  let K : Submodule k (S.obj.carrier ⊗[k] PolynomialForm k 1) :=
    (LinearMap.ker (map π).hom.toAlgHom.toLinearMap ⊓
      LinearMap.ker (eval S 0).hom.toAlgHom.toLinearMap).comap e.toLinearMap
  have hK : ∀ z, z ∈ K ↔
      (map π).hom.toAlgHom (e z) = 0 ∧ (eval S 0).hom.toAlgHom (e z) = 0 := fun z => Iff.rfl
  have hd : ∀ z, e (PolynomialForm.tensorD (degreeSign S) S.obj.d z) = (obj S).obj.d (e z) :=
    fun z => rfl
  have hcontr : ∀ z, (map π).hom.toAlgHom (e z) = 0 →
      (map π).hom.toAlgHom (e (PolynomialForm.tensorContraction (degreeSign S) 0 z)) = 0 := by
    intro z hz
    let L := LinearMap.rTensor (PolynomialForm k 1) π.hom.toAlgHom.toLinearMap
    have hL : ∀ w, (map π).hom.toAlgHom (e w) = ofTensor T (L w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a w => exact map_pure π a w
    rw [hL] at hz ⊢
    rw [PolynomialForm.rTensor_tensorContraction 0 (pT := degreeSign T)]
    · rw [(LinearEquiv.map_eq_zero_iff _).1 hz, map_zero, map_zero]
    · intro a
      induction a using DirectSum.Decomposition.inductionOn S.obj.deg with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
      | @homogeneous i a =>
        show π.hom.toAlgHom (degreeSign S a.1) = degreeSign T (π.hom.toAlgHom a.1)
        rw [degreeSign_apply a.2, map_zsmul, degreeSign_apply (π.hom.map_mem a.2)]
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨a, y, ha, -, hy, hxy⟩ := PolynomialForm.tensor_exists_constant_add_boundary
    degreeSign_degreeSign degreeSign_d S.obj.d_d 0 K
    (fun z hz => (hK _).2 ⟨by rw [hd, (map π).hom.map_d, ((hK z).1 hz).1, map_zero],
      by rw [hd, (eval S 0).hom.map_d, ((hK z).1 hz).2, map_zero]⟩)
    (fun z hz => (hK _).2 ⟨hcontr z ((hK z).1 hz).1, eval_contraction z⟩)
    ((hK x).2 ⟨hπ, h₀⟩) (e.injective (by rw [hd, hdx, map_zero]))
  have ha₀ : a = 0 := by
    have h := ((hK _).1 ha).2
    change (eval S 0).hom.toAlgHom (pure S a 1) = 0 at h
    rwa [← const_apply, eval_const] at h
  rw [ha₀, TensorProduct.zero_tmul, zero_add] at hxy
  refine ⟨decompose (obj S).obj.deg (e y) (m + 1), SetLike.coe_mem _, ?_, ?_, ?_⟩
  · rw [map_decompose, ((hK y).1 hy).1, decompose_zero]
    rfl
  · rw [map_decompose, ((hK y).1 hy).2, decompose_zero]
    rfl
  · rw [d_decompose, ← hd, ← hxy, add_sub_cancel_right, decompose_of_mem_same _ hx]

/-- A cycle of paths that starts at zero is the differential of such a path. -/
theorem exists_primitive_of_eval_zero {m : ℤ} {x : (obj S).obj.carrier}
    (hx : x ∈ (obj S).obj.deg m) (h₀ : (eval S 0).hom.toAlgHom x = 0)
    (hdx : (obj S).obj.d x = 0) :
    ∃ y ∈ (obj S).obj.deg (m + 1), (eval S 0).hom.toAlgHom y = 0 ∧ (obj S).obj.d y = x := by
  have hI : DGQuotient.IsDGIdeal S.obj ⊤ := ⟨fun _ _ => trivial, fun _ => trivial⟩
  let π : S ⟶ ⟨DGQuotient.quotient hI, DGQuotient.isGradedCommutative_quotient hI S.property⟩ :=
    ObjectProperty.homMk (DGQuotient.quotientMap hI)
  have h1 : π.hom.toAlgHom (1 : S.obj.carrier) = 0 := DGQuotient.mk_eq_zero.2 trivial
  have hπ : (map π).hom.toAlgHom x = 0 := by
    rw [← one_mul x, map_mul, show (1 : (obj S).obj.carrier) = (const S).hom.toAlgHom 1 from
      (map_one _).symm, map_const, h1, map_zero, zero_mul]
  obtain ⟨y, hy, -, hy₀, hdy⟩ := exists_primitive_of_start π hx hπ h₀ hdx
  exact ⟨y, hy, hy₀, hdy⟩

/-- A cycle of paths that vanishes at both ends and that `π ⊗ 1` kills is the differential of
such a path plus `a τ` for a cycle `a` that `π` kills. -/
theorem exists_boundary_add_tau (π : S ⟶ T) {m : ℤ} {x : (obj S).obj.carrier}
    (hx : x ∈ (obj S).obj.deg (m - 1)) (hπ : (map π).hom.toAlgHom x = 0)
    (h : ∀ v, (eval S v).hom.toAlgHom x = 0) (hdx : (obj S).obj.d x = 0) :
    ∃ y ∈ (obj S).obj.deg m, (map π).hom.toAlgHom y = 0 ∧
      (∀ v, (eval S v).hom.toAlgHom y = 0) ∧ ∃ a ∈ S.obj.deg m,
        π.hom.toAlgHom a = 0 ∧ S.obj.d a = 0 ∧
          x = (obj S).obj.d y + (const S).hom.toAlgHom a * tau S := by
  obtain ⟨y, hy, hπy, h₀, hdy⟩ := exists_primitive_of_start π hx hπ (h 0) hdx
  rw [sub_add_cancel] at hy
  let a := (eval S 1).hom.toAlgHom y
  have ha : a ∈ S.obj.deg m := (eval S 1).hom.map_mem hy
  have hπa : π.hom.toAlgHom a = 0 := by rw [← eval_map, hπy, map_zero]
  have hda : S.obj.d a = 0 := by rw [← (eval S 1).hom.map_d, hdy, h 1]
  have hca : (const S).hom.toAlgHom a ∈ (obj S).obj.deg m := (const S).hom.map_mem ha
  refine ⟨y - (const S).hom.toAlgHom a * coord S,
    sub_mem hy (by simpa using SetLike.mul_mem_graded hca coord_mem), ?_, fun v => ?_,
    (m.negOnePow : ℤ) • a, zsmul_mem ha _, by rw [map_zsmul, hπa, smul_zero],
    by rw [map_zsmul, hda, smul_zero], ?_⟩
  · rw [map_sub, hπy, map_mul, map_const, hπa, map_zero, zero_mul, sub_zero]
  · rw [map_sub, map_mul, eval_const, eval_coord]
    fin_cases v
    · simp [h₀]
    · simp [a]
  · rw [map_sub, (obj S).obj.d_mul _ hca, d_coord, ← (const S).hom.map_d, hda, map_zero, zero_mul,
      zero_add, hdy, map_zsmul, smul_mul_assoc, sub_add_cancel]

end DerivedGeometry.PathForms
