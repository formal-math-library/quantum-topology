/-
The labels of a group of isometries in the hyperboloid model.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Labels
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.OrbitDistance
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Basic

/-!
# Labels in the hyperboloid model

The isometries of hyperbolic space are linear on `ℝ⁴` and keep the future cone.  For a group of
isometries that acts properly, minus the Lorentz products with the points of an orbit make the
cone a label space: at the vector of a point they are the hyperbolic cosines of the distances.
The null vector of a coordinate of a cusp has as values the reciprocals of the heights of the orbit
in that coordinate, and two null vectors are proportional or have their sum in the cone.

## Main definitions

* `LowDimensionalTopology.Tower.lorentzRep`: the linear action of the isometries.
* `LowDimensionalTopology.Tower.distanceForm`: minus the Lorentz product with an orbit point.
* `LowDimensionalTopology.Tower.cuspVector`: the null vector of a coordinate of a cusp.

## Main results

* `LowDimensionalTopology.Tower.isLabelSpace_lorentz`: the label space.
* `LowDimensionalTopology.Tower.add_mem_futureCone_or_eq_smul`: two null vectors.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Real Set
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The vectors of four points of hyperbolic space that span `ℝ⁴`. -/
theorem span_range_toHyperboloid : Submodule.span ℝ (range toHyperboloid) = ⊤ := by
  obtain ⟨a, -, hv⟩ := exists_linearIndependent_toHyperboloid (U := univ) isOpen_univ
    ⟨mk 0 1 one_pos, trivial⟩
  refine top_le_iff.1 ((hv.span_eq_top_of_card_eq_finrank (by simp)).ge.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact mem_range_self _

/-- Linear maps equal on the hyperboloid are equal. -/
theorem linearMap_ext_toHyperboloid {T T' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}
    (h : ∀ p, T (toHyperboloid p) = T' (toHyperboloid p)) : T = T' :=
  LinearMap.ext_on span_range_toHyperboloid (by rintro _ ⟨p, rfl⟩; exact h p)

/-- The linear map of an isometry. -/
def lorentzMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
  (exists_linearMap_toHyperboloid g).choose

/-- The linear map moves the hyperboloid as the isometry moves the points. -/
theorem lorentzMap_toHyperboloid (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    lorentzMap g (toHyperboloid p) = toHyperboloid (g p) :=
  (exists_linearMap_toHyperboloid g).choose_spec.2 p

/-- Composites of isometries go to composites. -/
theorem lorentzMap_comp (g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    lorentzMap g ∘ₗ lorentzMap g' = lorentzMap (g * g') :=
  linearMap_ext_toHyperboloid fun p => by
    simp [lorentzMap_toHyperboloid, IsometryEquiv.mul_apply]

/-- The identity goes to the identity. -/
theorem lorentzMap_one : lorentzMap 1 = LinearMap.id :=
  linearMap_ext_toHyperboloid fun p => by simp [lorentzMap_toHyperboloid]

/-- **The linear action of the isometries** on `ℝ⁴`. -/
def lorentzRep : (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* ((Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) where
  toFun g := (LinearEquiv.ofLinearMap (lorentzMap g) (lorentzMap g⁻¹)
    (by rw [lorentzMap_comp, mul_inv_cancel, lorentzMap_one])
    (by rw [lorentzMap_comp, inv_mul_cancel, lorentzMap_one])).toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext (funext fun x => LinearMap.congr_fun lorentzMap_one x)
  map_mul' g g' := ContinuousLinearEquiv.ext (funext fun x =>
    (LinearMap.congr_fun (lorentzMap_comp g g') x).symm)

/-- The action on the hyperboloid. -/
theorem lorentzRep_toHyperboloid (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    lorentzRep g (toHyperboloid p) = toHyperboloid (g p) :=
  lorentzMap_toHyperboloid g p

/-- The action keeps the Lorentz product. -/
theorem lorentz_lorentzRep (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x y : Fin 4 → ℝ) :
    lorentz (lorentzRep g x) (lorentzRep g y) = lorentz x y :=
  (exists_linearMap_toHyperboloid g).choose_spec.1 x y

/-- A vector of the cone is a positive multiple of the vector of its point. -/
theorem smul_toHyperboloid_rayPoint {v : Fin 4 → ℝ} (hv : v ∈ futureCone) :
    √(-lorentz v v) • toHyperboloid (rayPoint v) = v := by
  rw [toHyperboloid_rayPoint hv, smul_smul, mul_inv_cancel₀ (sqrt_pos.2 (neg_pos.2 hv.1)).ne',
    one_smul]

/-- A positive multiple of the vector of a point is in the cone. -/
theorem smul_toHyperboloid_mem_futureCone {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace) :
    c • toHyperboloid p ∈ futureCone := by
  have h := toHyperboloid_mem_futureCone p
  refine ⟨?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, lorentz_toHyperboloid_self]
    nlinarith
  · simpa using mul_pos hc h.2

/-- The isometries keep the cone. -/
theorem lorentzRep_mem_futureCone (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) {v : Fin 4 → ℝ}
    (hv : v ∈ futureCone) : lorentzRep g v ∈ futureCone := by
  rw [← smul_toHyperboloid_rayPoint hv, map_smul, lorentzRep_toHyperboloid]
  exact smul_toHyperboloid_mem_futureCone (sqrt_pos.2 (neg_pos.2 hv.1)) _

/-- Two vectors of the cone have negative product. -/
theorem lorentz_neg_of_mem_futureCone {v w : Fin 4 → ℝ} (hv : v ∈ futureCone)
    (hw : w ∈ futureCone) : lorentz v w < 0 := by
  rw [← smul_toHyperboloid_rayPoint hv, ← smul_toHyperboloid_rayPoint hw]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, lorentz_toHyperboloid]
  have h1 := sqrt_pos.2 (neg_pos.2 hv.1)
  have h2 := sqrt_pos.2 (neg_pos.2 hw.1)
  have h3 := mul_pos (mul_pos h1 h2) (cosh_pos (dist (rayPoint v) (rayPoint w)))
  nlinarith

/-- The closed cone. -/
theorem closure_futureCone_subset :
    closure futureCone ⊆ {w | lorentz w w ≤ 0 ∧ 0 ≤ w 0} :=
  closure_minimal (fun _ hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_lorentz_self continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 0)))

/-- A vector of the cone has nonpositive product with the closed cone. -/
theorem lorentz_nonpos_of_mem_closure {v w : Fin 4 → ℝ} (hv : v ∈ futureCone)
    (hw : w ∈ closure futureCone) : lorentz v w ≤ 0 :=
  closure_minimal (fun _ hu => (lorentz_neg_of_mem_futureCone hv hu).le)
    (isClosed_le (LinearMap.continuous_of_finiteDimensional (lorentz v)) continuous_const) hw

/-- A nonzero vector of the closed cone has positive time. -/
theorem time_pos_of_mem_closure {w : Fin 4 → ℝ} (hw : w ∈ closure futureCone) (hne : w ≠ 0) :
    0 < w 0 := by
  obtain ⟨h1, h0⟩ := closure_futureCone_subset hw
  refine h0.lt_of_ne fun h => hne (funext fun i => ?_)
  rw [lorentz_apply, ← h] at h1
  have h2 : w 1 * w 1 + w 2 * w 2 + w 3 * w 3 ≤ 0 := by linarith
  simp only [Pi.zero_apply]
  refine mul_self_eq_zero.1 ?_
  fin_cases i <;> simp <;>
    nlinarith [mul_self_nonneg (w 1), mul_self_nonneg (w 2), mul_self_nonneg (w 3)]

/-- A nonzero vector of the closed cone has negative product with the vector of a point. -/
theorem lorentz_toHyperboloid_neg {w : Fin 4 → ℝ} (hw : w ∈ closure futureCone) (hne : w ≠ 0)
    (p : UpperHalfSpace) : lorentz (toHyperboloid p) w < 0 := by
  have hw0 := time_pos_of_mem_closure hw hne
  obtain ⟨h1, -⟩ := closure_futureCone_subset hw
  have hX := lorentz_toHyperboloid_self p
  have hX0 := toHyperboloid_zero_pos p
  generalize toHyperboloid p = X at hX hX0 ⊢
  rw [lorentz_apply] at h1 hX ⊢
  by_contra hle
  have hge : X 0 * w 0 ≤ X 1 * w 1 + X 2 * w 2 + X 3 * w 3 := by linarith
  have hpos : 0 < X 0 * w 0 := mul_pos hX0 hw0
  have hsq : (X 0 * w 0) ^ 2 ≤ (X 1 * w 1 + X 2 * w 2 + X 3 * w 3) ^ 2 :=
    pow_le_pow_left₀ hpos.le hge 2
  have hcs : (X 1 * w 1 + X 2 * w 2 + X 3 * w 3) ^ 2 ≤
      (X 1 * X 1 + X 2 * X 2 + X 3 * X 3) * (w 1 * w 1 + w 2 * w 2 + w 3 * w 3) := by
    linarith [sq_nonneg (X 1 * w 2 - X 2 * w 1), sq_nonneg (X 1 * w 3 - X 3 * w 1),
      sq_nonneg (X 2 * w 3 - X 3 * w 2)]
  have hb : (X 1 * X 1 + X 2 * X 2 + X 3 * X 3) * (w 1 * w 1 + w 2 * w 2 + w 3 * w 3) ≤
      (X 0 * X 0 - 1) * (w 0 * w 0) := by
    refine mul_le_mul (by linarith) (by linarith) (add_nonneg (add_nonneg (mul_self_nonneg _)
      (mul_self_nonneg _)) (mul_self_nonneg _)) ?_
    linarith [mul_self_nonneg (X 1), mul_self_nonneg (X 2), mul_self_nonneg (X 3)]
  nlinarith [mul_pos hw0 hw0]

/-- The time coordinate. -/
def timeForm : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0

/-- Minus the Lorentz product with an orbit point. -/
def distanceForm (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace) (γ : Γ) :
    (Fin 4 → ℝ) →L[ℝ] ℝ :=
  -LinearMap.toContinuousLinearMap (lorentz (toHyperboloid (γ.1 o)))

/-- The value of a form. -/
theorem distanceForm_apply {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (o : UpperHalfSpace)
    (γ : Γ) (v : Fin 4 → ℝ) :
    distanceForm Γ o γ v = -lorentz (toHyperboloid (γ.1 o)) v :=
  rfl

/-- At the vector of a point the forms are the hyperbolic cosines of the distances. -/
theorem distanceForm_toHyperboloid {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (o : UpperHalfSpace) (γ : Γ) (p : UpperHalfSpace) :
    distanceForm Γ o γ (toHyperboloid p) = cosh (dist (γ.1 o) p) := by
  rw [distanceForm_apply, lorentz_toHyperboloid, neg_neg]

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- **The label space of a complete structure** and a base point. -/
theorem isLabelSpace_lorentz (o : UpperHalfSpace) :
    IsLabelSpace (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ o) timeForm futureCone where
  isOpen := isOpen_futureCone
  smul_mem v hv c hc := by
    refine ⟨?_, by simpa using mul_pos hc hv.2⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have := mul_neg_of_pos_of_neg (mul_pos hc hc) hv.1
    linarith
  add_mem v hv w hw := by
    obtain ⟨h1, h0⟩ := closure_futureCone_subset hw
    have h2 := lorentz_nonpos_of_mem_closure hv hw
    refine ⟨?_, add_pos_of_pos_of_nonneg hv.2 h0⟩
    have hsymm : lorentz w v = lorentz v w := by simp only [lorentz_apply]; ring
    simp only [map_add, LinearMap.add_apply, hsymm]
    linarith [hv.1]
  time_pos w hw hne := time_pos_of_mem_closure hw hne
  map_future g v hv := lorentzRep_mem_futureCone g.1 hv
  apply_pos g v hv hne := neg_pos.2 (lorentz_toHyperboloid_neg hv hne (g.1 o))
  equivariant g h v := by
    show -lorentz (toHyperboloid ((g * h : S.Γ).1 o)) (lorentzRep g.1 v) = _
    rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, ← lorentzRep_toHyperboloid, lorentz_lorentzRep]
    rfl
  finite_le v hv c := by
    have hr := sqrt_pos.2 (neg_pos.2 hv.1)
    refine ((S.finite_setOf_mem_dist_le (rayPoint v) o (c / √(-lorentz v v))).preimage
      Subtype.val_injective.injOn).subset fun γ (hγ : distanceForm S.Γ o γ v ≤ c) => ⟨γ.2, ?_⟩
    rw [← smul_toHyperboloid_rayPoint hv, map_smul, distanceForm_toHyperboloid, smul_eq_mul] at hγ
    rw [dist_comm, le_div_iff₀ hr]
    calc dist (γ.1 o) (rayPoint v) * √(-lorentz v v)
        ≤ cosh (dist (γ.1 o) (rayPoint v)) * √(-lorentz v v) :=
          mul_le_mul_of_nonneg_right ((self_le_sinh_iff.2 dist_nonneg).trans (sinh_lt_cosh _).le)
            hr.le
      _ ≤ c := by linarith

/-- The group of a structure with orientation preserving group has no torsion. -/
theorem not_isOfFinOrder_of_ne_one (hor : S.Γ ≤ orientationPreserving) (g : S.Γ) (hg : g ≠ 1) :
    ¬IsOfFinOrder g := fun h =>
  hg (Subtype.ext (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hor
    (fun γ hγ p hp => S.free γ hγ p hp) g.2 (S.Γ.subtype.isOfFinOrder h)))

/-- The null vector of the centre of a coordinate of a cusp. -/
def cuspVector (g : SL(2, ℂ)) : Fin 4 → ℝ :=
  lorentzRep (moebius g) ![1, 0, 0, 1]

/-- The vector at infinity measures the heights. -/
theorem lorentz_toHyperboloid_infinity (p : UpperHalfSpace) :
    lorentz (toHyperboloid p) ![1, 0, 0, 1] = -(1 / p.t) := by
  have := p.t_pos.ne'
  simp [lorentz_apply, toHyperboloid]
  field_simp
  ring

/-- The values at the null vector of a cusp are the reciprocals of the heights in its
coordinate. -/
theorem distanceForm_cuspVector (g : SL(2, ℂ)) (o : UpperHalfSpace) (γ : S.Γ) :
    distanceForm S.Γ o γ (cuspVector g) = 1 / (g⁻¹ • γ.1 o).t := by
  have h : toHyperboloid (γ.1 o) = lorentzRep (moebius g) (toHyperboloid (g⁻¹ • γ.1 o)) := by
    rw [lorentzRep_toHyperboloid]
    exact congrArg toHyperboloid (smul_inv_smul g _).symm
  rw [distanceForm_apply, cuspVector, h, lorentz_lorentzRep, lorentz_toHyperboloid_infinity,
    neg_neg]

/-- The vector at infinity is in the closed cone. -/
theorem infinity_mem_closure : (![1, 0, 0, 1] : Fin 4 → ℝ) ∈ closure futureCone := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨![1 + ε / 2, 0, 0, 1], ⟨?_, ?_⟩, ?_⟩
  · simp [lorentz_apply]
    nlinarith
  · simp
    linarith
  · refine ((dist_pi_le_iff (half_pos hε).le).2 fun i => ?_).trans_lt (half_lt_self hε)
    fin_cases i <;> simp [abs_of_pos hε] <;> linarith

/-- The null vectors are null, in the closed cone and not zero. -/
theorem cuspVector_mem (g : SL(2, ℂ)) :
    lorentz (cuspVector g) (cuspVector g) = 0 ∧ cuspVector g ∈ closure futureCone ∧
      cuspVector g ∉ futureCone ∧ cuspVector g ≠ 0 := by
  have h0 : lorentz (cuspVector g) (cuspVector g) = 0 := by
    rw [cuspVector, lorentz_lorentzRep]
    simp [lorentz_apply]
  refine ⟨h0, ?_, fun h => h.1.ne h0, fun h => ?_⟩
  · exact map_mem_closure (f := fun v => lorentzRep (moebius g) v)
      (lorentzRep (moebius g)).continuous infinity_mem_closure
      (fun v hv => lorentzRep_mem_futureCone (moebius g) hv)
  · have := congrArg (lorentzRep (moebius g)).symm h
    rw [cuspVector, ContinuousLinearEquiv.symm_apply_apply, map_zero] at this
    simpa using congrFun this 0

/-- **Two null vectors** of the closed cone are proportional or have their sum in the cone. -/
theorem add_mem_futureCone_or_eq_smul {a b : Fin 4 → ℝ} (ha : lorentz a a = 0)
    (hb : lorentz b b = 0) (ha' : a ∈ closure futureCone) (hb' : b ∈ closure futureCone)
    (hne : a ≠ 0) : b + a ∈ futureCone ∨ ∃ c : ℝ, b = c • a := by
  have ha0 := time_pos_of_mem_closure ha' hne
  have hb0 := (closure_futureCone_subset hb').2
  rw [lorentz_apply] at ha hb
  -- the square of the sum is twice the product, which Cauchy and Schwarz bound
  by_cases hlt : a 1 * b 1 + a 2 * b 2 + a 3 * b 3 < a 0 * b 0
  · refine Or.inl ⟨?_, by simpa using add_pos_of_nonneg_of_pos hb0 ha0⟩
    simp only [lorentz_apply, Pi.add_apply]
    linarith
  refine Or.inr ⟨b 0 / a 0, funext fun i => ?_⟩
  have key : (a 0 * b 1 - b 0 * a 1) ^ 2 + (a 0 * b 2 - b 0 * a 2) ^ 2 +
      (a 0 * b 3 - b 0 * a 3) ^ 2 =
      2 * (a 0 * b 0) * (a 0 * b 0 - (a 1 * b 1 + a 2 * b 2 + a 3 * b 3)) := by
    linear_combination (a 0) ^ 2 * hb + (b 0) ^ 2 * ha
  have hle : 2 * (a 0 * b 0) * (a 0 * b 0 - (a 1 * b 1 + a 2 * b 2 + a 3 * b 3)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ha0.ne']
  refine sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm ?_ (sq_nonneg _)))
  fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (a 0 * b 1 - b 0 * a 1), sq_nonneg (a 0 * b 2 - b 0 * a 2),
      sq_nonneg (a 0 * b 3 - b 0 * a 3)]

end LowDimensionalTopology.Tower

end
