/-
The open-closed spin theory whose boundary conditions are the graded vector spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.SpinTheory.Cardy

/-!
# The open-closed spin theory over one point with an even Ramond state

The closed states are `K` for the Neveu–Schwarz circle and `K` for the Ramond circle, with even
Ramond states and the trace `x ↦ θ x`.  The boundary conditions are the finite-dimensional graded
vector spaces with all linear maps, with the trace `f ↦ c tr f`.  A Ramond state acts on a graded
space by the sign of the degree.  If `c ^ 2 = θ`, then the Cardy conditions hold.

## Main definitions

* `ComplementaryLemmas.GradedSpace`: a graded vector space, given by the degrees of a basis.
* `ComplementaryLemmas.GradedSpace.boundary`: the boundary conditions.
* `ComplementaryLemmas.GradedSpace.maps`: the maps between open and closed states.

## Main result

* `ComplementaryLemmas.GradedSpace.isCardy_maps`: the Cardy conditions.
-/

open CategoryTheory Matrix

universe u

namespace ComplementaryLemmas

/-- A `ℤ/2`-graded vector space of finite dimension, given by the degrees of the vectors of a
basis. -/
structure GradedSpace (K : Type u) where
  /-- The dimension. -/
  rank : ℕ
  /-- The basis vectors of odd degree. -/
  odd : Fin rank → Bool

namespace GradedSpace

variable {K : Type u} [Field K]

/-- A morphism is a linear map, which need not keep the degree, given by its matrix; the first one
stands on the left in a composite. -/
instance : Category (GradedSpace K) where
  Hom a b := Matrix (Fin a.rank) (Fin b.rank) K
  id _ := 1
  comp f g := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

instance : Preadditive (GradedSpace K) where
  homGroup a b := inferInstanceAs (AddCommGroup (Matrix (Fin a.rank) (Fin b.rank) K))
  add_comp _ _ _ f f' g := Matrix.add_mul f f' g
  comp_add _ _ _ f g g' := Matrix.mul_add f g g'

instance : Linear K (GradedSpace K) where
  homModule a b := inferInstanceAs (Module K (Matrix (Fin a.rank) (Fin b.rank) K))
  smul_comp _ _ _ r f g := Matrix.smul_mul r f g
  comp_smul _ _ _ f r g := Matrix.mul_smul f r g

/-- The matrix of a morphism. -/
def toMatrix (a b : GradedSpace K) : (a ⟶ b) →ₗ[K] Matrix (Fin a.rank) (Fin b.rank) K :=
  (LinearMap.id : Matrix (Fin a.rank) (Fin b.rank) K →ₗ[K] _)

/-- A morphism is given by its matrix. -/
theorem toMatrix_injective (a b : GradedSpace K) : Function.Injective (toMatrix a b) :=
  fun _ _ h => h

variable {a b d : GradedSpace K}

/-- The matrix of a composite is the product. -/
theorem toMatrix_comp (f : a ⟶ b) (g : b ⟶ d) :
    toMatrix a d (f ≫ g) = toMatrix a b f * toMatrix b d g :=
  rfl

/-- The sign of the degree of a basis vector. -/
def sign (a : GradedSpace K) (i : Fin a.rank) : K := if a.odd i then -1 else 1

/-- A sign squares to one. -/
theorem sign_mul_sign (a : GradedSpace K) (i : Fin a.rank) : a.sign i * a.sign i = 1 := by
  unfold sign
  split_ifs <;> simp

/-- The diagonal matrix of the signs of the degrees. -/
def signs (a : GradedSpace K) : Matrix (Fin a.rank) (Fin a.rank) K := diagonal a.sign

/-- The matrix of signs squares to one. -/
theorem signs_mul_signs (a : GradedSpace K) : a.signs * a.signs = 1 := by
  rw [signs, diagonal_mul_diagonal]
  simp only [sign_mul_sign, diagonal_one]

/-- The involution which is `1` on the maps that keep the degree and `-1` on those that change
it. -/
def parity (a b : GradedSpace K) : (a ⟶ b) →ₗ[K] (a ⟶ b) :=
  ({ toFun := fun f => a.signs * f * b.signs
     map_add' := fun f g => by rw [Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun r f => by simp } :
    Matrix (Fin a.rank) (Fin b.rank) K →ₗ[K] Matrix (Fin a.rank) (Fin b.rank) K)

/-- The parity multiplies the matrix by the signs on both sides. -/
theorem toMatrix_parity (f : a ⟶ b) :
    toMatrix a b (parity a b f) = a.signs * toMatrix a b f * b.signs :=
  rfl

/-- The trace of a linear map. -/
def matrixTrace (a : GradedSpace K) : (a ⟶ a) →ₗ[K] K :=
  (traceLinearMap (Fin a.rank) K K : Matrix (Fin a.rank) (Fin a.rank) K →ₗ[K] K)

/-- The trace of a map is that of its matrix. -/
theorem matrixTrace_apply (f : a ⟶ a) : matrixTrace a f = (toMatrix a a f).trace := rfl

/-- The supertrace of a linear map. -/
def supertrace (a : GradedSpace K) : (a ⟶ a) →ₗ[K] K :=
  ((traceLinearMap (Fin a.rank) K K).comp (LinearMap.mulLeft K a.signs) :
    Matrix (Fin a.rank) (Fin a.rank) K →ₗ[K] K)

/-- The supertrace is the trace after multiplication by the signs. -/
theorem supertrace_apply (f : a ⟶ a) : supertrace a f = (a.signs * toMatrix a a f).trace := rfl

/-- The matrix units. -/
def unit (a b : GradedSpace K) (p : Fin a.rank × Fin b.rank) : a ⟶ b :=
  (single p.1 p.2 1 : Matrix (Fin a.rank) (Fin b.rank) K)

/-- The matrix units and their duals are dual bases for the trace `f ↦ c tr f`. -/
theorem sum_trace_smul_unit {c : K} (hc : c ≠ 0) (y : b ⟶ a) :
    ∑ p, (c • matrixTrace a) (unit a b p ≫ y) • c⁻¹ • unit b a p.swap = y := by
  have h : ∀ p, toMatrix b a ((c • matrixTrace a) (unit a b p ≫ y) • c⁻¹ • unit b a p.swap) =
      single p.2 p.1 (toMatrix b a y p.2 p.1) := fun p => by
    rw [smul_smul, LinearMap.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hc, one_mul,
      map_smul]
    have h₁ : matrixTrace a (unit a b p ≫ y) = toMatrix b a y p.2 p.1 :=
      (trace_single_mul p.1 p.2 1 (toMatrix b a y)).trans (one_mul _)
    rw [h₁]
    exact (smul_single _ _ _ _).trans (congrArg _ (mul_one _))
  refine toMatrix_injective b a ?_
  rw [map_sum, Finset.sum_congr rfl fun p _ => h p, Fintype.sum_prod_type, Finset.sum_comm]
  exact (matrix_eq_sum_single _).symm

/-- A morphism composed with a matrix unit and its dual. -/
theorem toMatrix_unit_comp_comp (c : K) (f : b ⟶ b) (p : Fin a.rank × Fin b.rank) :
    toMatrix a a (unit a b p ≫ f ≫ (c⁻¹ • unit b a p.swap)) =
      c⁻¹ • single p.1 p.1 (toMatrix b b f p.2 p.2) := by
  rw [Linear.comp_smul, Linear.comp_smul, map_smul, toMatrix_comp, toMatrix_comp,
    ← Matrix.mul_assoc]
  refine congrArg (c⁻¹ • ·) ((single_mul_mul_single _ _ _ _ _ _ _).trans ?_)
  rw [one_mul, mul_one]
  rfl

/-- The sum of a morphism composed with the matrix units and their duals. -/
theorem toMatrix_sum_unit_comp_comp (c : K) (f : b ⟶ b) :
    toMatrix a a (∑ p, unit a b p ≫ f ≫ (c⁻¹ • unit b a p.swap)) = (c⁻¹ * matrixTrace b f) • 1 := by
  rw [map_sum, Finset.sum_congr rfl fun p _ => toMatrix_unit_comp_comp c f p, ← Finset.smul_sum,
    SpinTheory.sum_single_diag, smul_smul]
  rfl

/-- The parity of a matrix unit. -/
theorem parity_unit (p : Fin a.rank × Fin b.rank) :
    parity a b (unit a b p) = (a.sign p.1 * b.sign p.2) • unit a b p := by
  refine toMatrix_injective a b ?_
  rw [toMatrix_parity, map_smul]
  refine Matrix.ext fun i j => ?_
  rw [signs, signs, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]
  change a.sign i * single p.1 p.2 1 i j * b.sign j = a.sign p.1 * b.sign p.2 * single p.1 p.2 1 i j
  rw [single_apply]
  split_ifs with h
  · rw [← h.1, ← h.2]
    ring
  · simp

/-- With the sign of the parity of the units the sum is the supertrace times the sign. -/
theorem toMatrix_sum_parity_unit_comp_comp (c : K) (f : b ⟶ b) :
    toMatrix a a (∑ p, parity a b (unit a b p) ≫ f ≫ (c⁻¹ • unit b a p.swap)) =
      (c⁻¹ * supertrace b f) • a.signs := by
  have h : ∀ p, toMatrix a a (parity a b (unit a b p) ≫ f ≫ (c⁻¹ • unit b a p.swap)) =
      c⁻¹ • (a.signs * single p.1 p.1 ((b.signs * toMatrix b b f) p.2 p.2)) := fun p => by
    rw [parity_unit, Linear.smul_comp, map_smul, toMatrix_unit_comp_comp, signs, signs,
      smul_comm, Matrix.diagonal_mul]
    congr 1
    refine Matrix.ext fun i j => ?_
    rw [Matrix.diagonal_mul, Matrix.smul_apply, single_apply, single_apply]
    split_ifs with h
    · rw [← h.1, smul_eq_mul]
      ring
    · simp
  rw [map_sum, Finset.sum_congr rfl fun p _ => h p, ← Finset.smul_sum, ← Matrix.mul_sum,
    SpinTheory.sum_single_diag, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rfl

/-- The trace form is non-degenerate. -/
theorem eq_zero_of_trace (f : a ⟶ b) (h : ∀ g : b ⟶ a, matrixTrace a (f ≫ g) = 0) : f = 0 := by
  refine toMatrix_injective a b (Matrix.ext fun i j => ?_)
  have h₁ := h (single j i 1 : Matrix (Fin b.rank) (Fin a.rank) K)
  rw [matrixTrace_apply, toMatrix_comp] at h₁
  refine Eq.trans ?_ h₁
  exact ((Matrix.trace_mul_single (toMatrix a b f) j i 1).trans (mul_one _)).symm

variable [NeZero (2 : K)]

/-- The graded vector spaces with all linear maps as the boundary conditions of a spin theory, with
the trace `f ↦ c tr f`. -/
def boundary {c : K} (hc : c ≠ 0) : SpinBoundaryCategory K (GradedSpace K) where
  grading := parity
  traceMap a := c • matrixTrace a
  finite a b := inferInstanceAs (Module.Finite K (Matrix (Fin a.rank) (Fin b.rank) K))
  grading_grading {a b} f := toMatrix_injective a b (by
    rw [toMatrix_parity, toMatrix_parity]
    simp only [Matrix.mul_assoc, signs_mul_signs, Matrix.mul_one]
    rw [← Matrix.mul_assoc, signs_mul_signs, Matrix.one_mul])
  grading_comp {a b d} f g := toMatrix_injective a d (by
    rw [toMatrix_parity, toMatrix_comp, toMatrix_comp, toMatrix_parity, toMatrix_parity]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc b.signs, signs_mul_signs, Matrix.one_mul])
  traceMap_grading {a} f := congrArg (c * ·) (by
    rw [matrixTrace_apply, toMatrix_parity, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      signs_mul_signs, Matrix.mul_one]
    rfl)
  traceMap_comm f g := congrArg (c * ·) (trace_mul_comm f g)
  nondegenerate f h := eq_zero_of_trace f fun g => (mul_eq_zero.1 (h g)).resolve_left hc

/-- The action of the Neveu–Schwarz state `x` on a graded space: the multiplication by `x`. -/
def toNS (a : GradedSpace K) : K →ₗ[K] (a ⟶ a) := LinearMap.toSpanSingleton K (a ⟶ a) (𝟙 a)

/-- The action of the Ramond state `x` on a graded space: `x` times the sign of the degree. -/
def toR (a : GradedSpace K) : K →ₗ[K] (a ⟶ a) := LinearMap.toSpanSingleton K (a ⟶ a) a.signs

omit [NeZero (2 : K)] in
/-- The matrix of the action of a Neveu–Schwarz state. -/
theorem toMatrix_toNS (a : GradedSpace K) (x : K) : toMatrix a a (toNS a x) = x • 1 := rfl

omit [NeZero (2 : K)] in
/-- The matrix of the action of a Ramond state. -/
theorem toMatrix_toR (a : GradedSpace K) (x : K) : toMatrix a a (toR a x) = x • a.signs := rfl

/-- The maps between the closed states over a point with an even Ramond state and the open states
of the graded vector spaces: a Ramond state acts by the sign of the degree, and the maps back are
adjoint. -/
def maps {c θ : K} (hc : c ≠ 0) (hθ : θ ≠ 0) :
    (SpinTheory.point hθ (one_mul (1 : K))).BoundaryMaps (boundary hc) where
  toNS := toNS
  fromNS a := (c / θ) • matrixTrace a
  toR := toR
  fromR a := (c / θ) • supertrace a
  toNS_one a := one_smul K (𝟙 a)
  toNS_mul a x y := toMatrix_injective a a (by
    simp [toMatrix_comp, toMatrix_toNS, smul_smul, mul_comm])
  toR_comp_toR a x y := toMatrix_injective a a (by
    rw [toMatrix_comp, toMatrix_toR, toMatrix_toR, toMatrix_toNS]
    simp [SpinTheory.point, smul_smul, mul_comm, signs_mul_signs])
  toNS_comp_toR a x y := toMatrix_injective a a (by
    simp [toMatrix_comp, toMatrix_toNS, toMatrix_toR, smul_smul, mul_comm])
  grading_toNS a x := toMatrix_injective a a (by
    refine (toMatrix_parity _).trans ?_
    rw [toMatrix_toNS]
    simp [signs_mul_signs])
  grading_toR a x := toMatrix_injective a a (by
    refine (toMatrix_parity _).trans ?_
    rw [toMatrix_toR, toMatrix_toR]
    simp [SpinTheory.point, signs_mul_signs])
  fromNS_grading a ψ := congrArg ((c / θ) * ·) (by
    refine (congrArg Matrix.trace (toMatrix_parity ψ)).trans ?_
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, signs_mul_signs, Matrix.mul_one]
    rfl)
  fromR_grading a ψ := by
    refine Eq.trans (congrArg ((c / θ) * ·) ?_) (one_mul _).symm
    refine (congrArg (fun M => (a.signs * M).trace) (toMatrix_parity ψ)).trans ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, signs_mul_signs, Matrix.one_mul, trace_mul_comm]
    rfl
  adjoint_ns a x ψ := by
    change c * (toMatrix a a (toNS a x ≫ ψ)).trace = θ * (x * ((c / θ) * (toMatrix a a ψ).trace))
    rw [toMatrix_comp, toMatrix_toNS]
    simp only [smul_mul, one_mul, trace_smul, smul_eq_mul]
    field_simp
  adjoint_r a x ψ := by
    change c * (toMatrix a a (toR a x ≫ ψ)).trace =
      θ * (x * ((c / θ) * (a.signs * toMatrix a a ψ).trace))
    rw [toMatrix_comp, toMatrix_toR]
    simp only [smul_mul, trace_smul, smul_eq_mul]
    field_simp
  central_ns {a b} x ψ := toMatrix_injective a b (by
    simp [toMatrix_comp, toMatrix_toNS])
  central_r_even {a b} x ψ _ := toMatrix_injective a b (by
    rw [toMatrix_comp, toMatrix_comp, toMatrix_toR, toMatrix_toR]
    refine Eq.trans ?_ (congrArg (· * x • b.signs) (toMatrix_parity ψ)).symm
    simp [Matrix.mul_assoc, signs_mul_signs])
  central_r_odd x ψ hx := by
    have h : x = 0 := by
      have h' : 1 * x = -x := hx
      have h2 : 2 * x = 0 := by linear_combination h'
      exact (mul_eq_zero.1 h2).resolve_left (NeZero.ne 2)
    simp [h]

/-- The graded vector spaces and the closed states over a point with an even Ramond state form an
open-closed spin theory: if `c ^ 2 = θ`, then the Cardy conditions hold. -/
theorem isCardy_maps {c θ : K} (hc : c ≠ 0) (hθ : θ ≠ 0) (h : c ^ 2 = θ) :
    (maps hc hθ).IsCardy := by
  intro a b n u w huw ψ
  have hsum := (congrArg (toMatrix a a) (SpinTheory.sum_comp_comp_eq (c • matrixTrace a) u huw
    (fun y => sum_trace_smul_unit hc y) LinearMap.id ψ)).trans (toMatrix_sum_unit_comp_comp c ψ)
  have hpar := (congrArg (toMatrix a a) (SpinTheory.sum_comp_comp_eq (c • matrixTrace a) u huw
    (fun y => sum_trace_smul_unit hc y) (parity a b) ψ)).trans
      (toMatrix_sum_parity_unit_comp_comp c ψ)
  have hcθ : c / θ = c⁻¹ := by
    field_simp
    exact h
  have hns : toMatrix a a ((maps hc hθ).toNS a ((maps hc hθ).fromNS b ψ)) =
      (c⁻¹ * matrixTrace b ψ) • 1 := by
    rw [← hcθ]
    exact toMatrix_toNS a _
  have hr : toMatrix a a ((maps hc hθ).toR a ((maps hc hθ).fromR b ψ)) =
      (c⁻¹ * supertrace b ψ) • a.signs := by
    rw [← hcθ]
    exact toMatrix_toR a _
  refine ⟨fun _ => ⟨toMatrix_injective a a (hns.trans hsum.symm),
    toMatrix_injective a a (hr.trans hpar.symm)⟩, fun hψ => ?_⟩
  have hzero : ∀ x : K, x = -x → x = 0 := fun x hx =>
    (mul_eq_zero.1 ((two_mul x).trans (add_eq_zero_iff_eq_neg.2 hx))).resolve_left (NeZero.ne 2)
  have ht : matrixTrace b ψ = 0 := hzero _ (by
    rw [← map_neg, ← hψ]
    exact (mul_left_cancel₀ hc ((boundary hc).traceMap_grading ψ)).symm)
  have hs : supertrace b ψ = 0 := hzero _ (by
    rw [← map_neg, ← hψ]
    exact (mul_left_cancel₀ (div_ne_zero hc hθ) (((maps hc hθ).fromR_grading b ψ).trans
      (one_mul _))).symm)
  rw [ht, mul_zero, zero_smul] at hns hsum
  rw [hs, mul_zero, zero_smul] at hr hpar
  exact ⟨toMatrix_injective a a (hns.trans hpar.symm),
    toMatrix_injective a a (hr.trans hsum.symm)⟩

end GradedSpace

end ComplementaryLemmas
