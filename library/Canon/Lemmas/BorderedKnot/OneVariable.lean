/-
The complex in one variable inside a complex over F[U,V]/(UV).
-/
import Canon.BorderedKnot.UVComplex
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Back to one variable

Setting `U` to zero takes `F[U, V] / (U V)` to the polynomial ring in one variable, and `t ↦ V`
is a section.  A complex whose differential involves no `U` is the extension of its reduction: the
complex in one variable is a direct summand of it, so its homology is one of the homology.

## Main definitions

* `BorderedKnot.UVRing.onV`: the reduction, with section `BorderedKnot.UVRing.ofV`.
* `BorderedKnot.BigradedUVComplex.onVDifferential`: the differential in one variable.

## Main results

* `BorderedKnot.UVRing.exists_quotient_equiv`: setting `U` to zero gives polynomials in `V`.
* `BorderedKnot.BigradedUVComplex.onVDifferential_sq`: it squares to zero.
* `BorderedKnot.BigradedUVComplex.cycle_ofV_iff`, `BorderedKnot.BigradedUVComplex.boundary_ofV_iff`:
  its cycles and boundaries are those of the complex in one variable.
-/

namespace BorderedKnot

open Polynomial

set_option maxSynthPendingDepth 3

namespace UVRing

/-- `U ↦ 0` and `V ↦ t`. -/
noncomputable def onV : UVRing →+* (ZMod 2)[X] :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom Polynomial.C ![0, X]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp

/-- The reduction undoes the section. -/
theorem onV_ofV (p : (ZMod 2)[X]) : onV (ofV p) = p := by
  suffices onV.comp ofV = RingHom.id _ from RingHom.congr_fun this p
  refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  simp [ofV, onV, V]

/-- A polynomial in `V` comes from its reduction. -/
theorem ofV_onV {r : UVRing} (hr : r ∈ Subring.closure {V}) : ofV (onV r) = r := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    simp [ofV, onV, V]
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]
  | mul x y _ _ hx hy => simp [hx, hy]

/-- **Setting `U` to zero** turns `F[U, V] / (U V)` into the polynomial ring in the variable `V`. -/
theorem exists_quotient_equiv :
    ∃ e : UVRing ⧸ Ideal.span {U} ≃+* (ZMod 2)[X], e (Ideal.Quotient.mk _ V) = X := by
  have hU : ∀ a ∈ Ideal.span {U}, onV a = 0 := fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [onV, U]
  refine ⟨.ofRingHom (Ideal.Quotient.lift _ onV hU) ((Ideal.Quotient.mk _).comp ofV)
    (RingHom.ext onV_ofV) ?_, by simp [onV, V]⟩
  refine Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext
    (MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_))
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by decide +revert
    · rw [map_zero, map_zero, map_zero]
    · rw [map_one, map_one, map_one]
  · fin_cases i
    · change Ideal.Quotient.mk _ (ofV (onV U)) = Ideal.Quotient.mk _ U
      have h := Ideal.mem_span_singleton_self U
      rw [hU U h, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem.2 h]
    · simp [onV, ofV, V]

end UVRing

namespace BigradedUVComplex

variable (C : BigradedUVComplex)

/-- The differential in one variable. -/
noncomputable def onVDifferential :
    (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C.Gen →₀ (ZMod 2)[X] :=
  Finsupp.linearCombination _ fun g =>
    (C.differential (Finsupp.single g 1)).mapRange UVRing.onV (map_zero _)

/-- Setting `U` to zero commutes with the differentials. -/
theorem mapRange_onV_differential (v : C.Gen →₀ UVRing) :
    (C.differential v).mapRange UVRing.onV (map_zero _) =
      C.onVDifferential (v.mapRange UVRing.onV (map_zero _)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw =>
    rw [map_add, Finsupp.mapRange_add (map_add _), hu, hw, Finsupp.mapRange_add (map_add _),
      map_add]
  | single g c =>
    rw [← Finsupp.smul_single_one g c, map_smul, Finsupp.smul_single_one g c,
      Finsupp.mapRange_single, onVDifferential, Finsupp.linearCombination_single]
    ext h
    simp

variable {C}

/-- For a differential without `U` the section is a map of complexes. -/
theorem differential_mapRange_ofV
    (hV : ∀ g h, C.differential (Finsupp.single g 1) h ∈ Subring.closure {UVRing.V})
    (v : C.Gen →₀ (ZMod 2)[X]) :
    C.differential (v.mapRange UVRing.ofV (map_zero _)) =
      (C.onVDifferential v).mapRange UVRing.ofV (map_zero _) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hu, hw, map_add,
      Finsupp.mapRange_add (map_add _)]
  | single g c =>
    rw [Finsupp.mapRange_single, ← Finsupp.smul_single_one g (UVRing.ofV c), map_smul,
      onVDifferential, Finsupp.linearCombination_single]
    ext h
    simp [UVRing.ofV_onV (hV g h)]

/-- The differential in one variable squares to zero. -/
theorem onVDifferential_sq (hC : C.IsComplex) (v : C.Gen →₀ (ZMod 2)[X]) :
    C.onVDifferential (C.onVDifferential v) = 0 := by
  have hsec : ∀ w : C.Gen →₀ (ZMod 2)[X],
      (w.mapRange UVRing.ofV (map_zero _)).mapRange UVRing.onV (map_zero _) = w := fun w =>
    Finsupp.ext fun g => by simp [UVRing.onV_ofV]
  conv_lhs => rw [← hsec v, ← C.mapRange_onV_differential, ← C.mapRange_onV_differential]
  rw [show C.differential (C.differential (v.mapRange UVRing.ofV (map_zero _))) = 0 from
    LinearMap.congr_fun hC.1 _]
  simp

/-- A cycle in one variable is one of the complex, and conversely. -/
theorem cycle_ofV_iff
    (hV : ∀ g h, C.differential (Finsupp.single g 1) h ∈ Subring.closure {UVRing.V})
    (z : C.Gen →₀ (ZMod 2)[X]) :
    C.differential (z.mapRange UVRing.ofV (map_zero _)) = 0 ↔ C.onVDifferential z = 0 := by
  rw [differential_mapRange_ofV hV]
  refine ⟨fun h => Finsupp.ext fun g => ?_, fun h => by rw [h]; simp⟩
  have := congrArg UVRing.onV (DFunLike.congr_fun h g)
  simpa [UVRing.onV_ofV] using this

/-- An element in one variable bounds in the complex exactly when it bounds in one variable. -/
theorem boundary_ofV_iff
    (hV : ∀ g h, C.differential (Finsupp.single g 1) h ∈ Subring.closure {UVRing.V})
    (z : C.Gen →₀ (ZMod 2)[X]) :
    z.mapRange UVRing.ofV (map_zero _) ∈ LinearMap.range C.differential ↔
      z ∈ LinearMap.range C.onVDifferential := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.mapRange UVRing.onV (map_zero _), ?_⟩
    rw [← C.mapRange_onV_differential, hw]
    exact Finsupp.ext fun g => by simp [UVRing.onV_ofV]
  · rintro ⟨w, rfl⟩
    exact ⟨_, differential_mapRange_ofV hV w⟩

end BigradedUVComplex

namespace BigradedVComplex

variable (C : BigradedVComplex 1)

/-- The differential of an extension of scalars on a basis element. -/
theorem extendScalars_single_one (g : C.Gen) :
    C.extendScalars.differential (Finsupp.single g 1) =
      ∑ h : C.Gen, Finsupp.single h (UVRing.ofV (C.coefficient g h)) :=
  (Finsupp.linearCombination_single UVRing _ _).trans (one_smul _ _)

/-- **Setting `U` to zero in the extension of scalars gives the complex back.** -/
theorem onVDifferential_extendScalars (g : C.Gen) :
    C.extendScalars.onVDifferential (Finsupp.single g 1) =
      ∑ h : C.Gen, Finsupp.single h (C.coefficient g h) := by
  rw [BigradedUVComplex.onVDifferential, Finsupp.linearCombination_single, one_smul,
    extendScalars_single_one, Finsupp.mapRange_finsetSum]
  simp only [Finsupp.mapRange_single, UVRing.onV_ofV]

/-- An extension of scalars involves no `U`. -/
theorem extendScalars_mem_closure (g h : C.Gen) :
    C.extendScalars.differential (Finsupp.single g 1) h ∈ Subring.closure {UVRing.V} := by
  classical
  rw [extendScalars_single_one, Finsupp.finsetSum_apply]
  refine Subring.sum_mem _ fun k _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · induction C.coefficient g k using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
    | monomial n r =>
      rw [UVRing.ofV, coe_eval₂RingHom, eval₂_monomial]
      rcases (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r with rfl | rfl
      · rw [map_zero, zero_mul]
        exact Subring.zero_mem _
      · rw [map_one, one_mul]
        exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) n
  · exact Subring.zero_mem _

end BigradedVComplex

end BorderedKnot
