import Canon.Lemmas.AlgebraicGeometry.StandardTorusAtlas
import Canon.Lemmas.AlgebraicGeometry.FieldPoint
import Canon.Lemmas.AlgebraicGeometry.LaurentRealPoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic coordinates of the positive points of a positive atlas

The coordinates of a real point in a chart of a positive atlas are read on a partial map that
represents the inverse of the chart; they do not depend on that partial map.  So the
logarithmic coordinates of a positive point are the logarithms of its coordinates on any such
partial map, and these coordinates are positive.

For the standard torus `𝔾_mⁿ` with its identity chart, the positive points are the real points
with positive coordinates, a real point is determined by its coordinates, and the logarithmic
coordinates are a bijection from the positive part onto `ℝⁿ`.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

/-- The coordinates of a real point in a chart do not depend on the partial map chosen to
represent the inverse of the chart. -/
theorem standardTorus.coordinateValue_eq_of_toRationalMap_eq {n : ℕ} {X : Scheme.{0}}
    {g g' : X.PartialMap (standardTorus n)} (h : g.toRationalMap = g'.toRationalMap)
    (q : Spec (.of ℝ) ⟶ g.domain) (q' : Spec (.of ℝ) ⟶ g'.domain)
    (hq : q ≫ g.domain.ι = q' ≫ g'.domain.ι) (j : Fin n) :
    standardTorus.coordinateValue (q ≫ g.hom) j =
      standardTorus.coordinateValue (q' ≫ g'.hom) j := by
  have key := Scheme.PartialMap.appTop_comp_eq_of_equiv
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h) q q' hq
  simp only [standardTorus.coordinateValue, CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg (fun t => (Scheme.ΓSpecIso (.of ℝ)).hom.hom t) (key _)

namespace PositiveAtlas

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- The coordinates of a positive point in the chart `α`, read on any partial map that represents
the inverse of the chart, are positive. -/
theorem coordinateValue_pos (α : A.Index) (p : A.positivePart)
    (g : X.PartialMap (standardTorus n)) (q : Spec (.of ℝ) ⟶ g.domain)
    (hg : g.toRationalMap = (A.chart α).symm.toRationalMap) (hq : q ≫ g.domain.ι = p.1)
    (j : Fin n) : 0 < standardTorus.coordinateValue (q ≫ g.hom) j := by
  obtain ⟨g', q', hg', hq', hpos⟩ := p.2 α
  rw [standardTorus.coordinateValue_eq_of_toRationalMap_eq (hg.trans hg'.symm) q q'
    (hq.trans hq'.symm) j]
  exact hpos j

/-- The logarithmic coordinates of a positive point in the chart `α` are the logarithms of its
coordinates, read on any partial map that represents the inverse of the chart. -/
theorem logCoordinates_eq (α : A.Index) (p : A.positivePart)
    (g : X.PartialMap (standardTorus n)) (q : Spec (.of ℝ) ⟶ g.domain)
    (hg : g.toRationalMap = (A.chart α).symm.toRationalMap) (hq : q ≫ g.domain.ι = p.1)
    (j : Fin n) :
    A.logCoordinates α p j = Real.log (standardTorus.coordinateValue (q ≫ g.hom) j) := by
  have h := (p.2 α).choose_spec.choose_spec
  exact congrArg Real.log (standardTorus.coordinateValue_eq_of_toRationalMap_eq
    (h.1.trans hg.symm) (p.2 α).choose_spec.choose q (h.2.1.trans hq.symm) j)

end PositiveAtlas

end AlgebraicGeometry

namespace StandardTorusAtlas

open AlgebraicGeometry AlgebraicGeometry.LaurentRealPoint

variable {n : ℕ}

/-- The coordinates of the real point `pointAt u` of the torus are the entries of `u`. -/
theorem coordinateValue_pointAt (u : Fin n → ℝˣ) (j : Fin n) :
    standardTorus.coordinateValue (pointAt u) j = u j := by
  rw [standardTorus.coordinateValue, pointAt, ΓSpecIso_inv_appTop_hom]
  exact evalAt_x u j

/-- The positive part of the torus `𝔾_mⁿ` with its identity chart: the real points all of whose
coordinates are positive. -/
theorem mem_positivePart_tautAtlas_iff (p : Spec (.of ℝ) ⟶ standardTorus n) :
    p ∈ (tautAtlas n).positivePart ↔ ∀ j, 0 < standardTorus.coordinateValue p j := by
  obtain ⟨q', hq', hq''⟩ := Scheme.Hom.exists_lift_toPartialMap (𝟙 (standardTorus n)) p
  rw [Category.comp_id] at hq''
  constructor
  · intro hp j
    obtain ⟨g, q, hg, hq, hpos⟩ := hp ()
    have := standardTorus.coordinateValue_eq_of_toRationalMap_eq
      (hg.trans (Scheme.PartialIso.toRationalMap_refl_symm _)) q q' (hq.trans hq'.symm) j
    rw [hq''] at this
    rw [← this]
    exact hpos j
  · intro h _
    refine ⟨Scheme.Hom.toPartialMap (𝟙 (standardTorus n)), q',
      (Scheme.PartialIso.toRationalMap_refl_symm _).symm, hq', fun j => ?_⟩
    rw [hq'']
    exact h j

/-- The real point of the torus with coordinates `u` is positive exactly when every `u j` is
positive. -/
theorem pointAt_mem_positivePart_iff (u : Fin n → ℝˣ) :
    pointAt u ∈ (tautAtlas n).positivePart ↔ ∀ j, 0 < (u j : ℝ) := by
  simp only [mem_positivePart_tautAtlas_iff, coordinateValue_pointAt]

/-- The logarithmic coordinates of a positive point of the torus in the identity chart are the
logarithms of its coordinates. -/
theorem logCoordinates_tautAtlas (p : (tautAtlas n).positivePart) (j : Fin n) :
    (tautAtlas n).logCoordinates () p j = Real.log (standardTorus.coordinateValue p.1 j) := by
  obtain ⟨q', hq', hq''⟩ := Scheme.Hom.exists_lift_toPartialMap (𝟙 (standardTorus n)) p.1
  rw [PositiveAtlas.logCoordinates_eq (tautAtlas n) () p _ q'
    (Scheme.PartialIso.toRationalMap_refl_symm _).symm hq' j, hq'', Category.comp_id]

/-- The positive point of the torus `𝔾_mⁿ` whose coordinates are the exponentials of the entries
of `y`. -/
def expPoint (y : Fin n → ℝ) : (tautAtlas n).positivePart :=
  ⟨pointAt fun j => Units.mk0 (Real.exp (y j)) (Real.exp_pos _).ne',
    (pointAt_mem_positivePart_iff _).mpr fun j => Real.exp_pos (y j)⟩

/-- The logarithmic coordinates of `expPoint y` are the entries of `y`. -/
theorem logCoordinates_expPoint (y : Fin n → ℝ) (j : Fin n) :
    (tautAtlas n).logCoordinates () (expPoint y) j = y j := by
  rw [logCoordinates_tautAtlas]
  show Real.log (standardTorus.coordinateValue (pointAt _) j) = y j
  rw [coordinateValue_pointAt, Units.val_mk0, Real.log_exp]

/-- Two ring homomorphisms from the Laurent polynomials to the real numbers that agree on the
coordinates `xⱼ` are equal. -/
theorem ringHom_ext_x {φ φ' : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ}
    (h : ∀ j, φ (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) =
      φ' (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) : φ = φ' := by
  have hmul : ∀ (ψ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ) (a b : Fin n →₀ ℤ),
      ψ (AddMonoidAlgebra.single (a + b) (1 : ℚ)) =
        ψ (AddMonoidAlgebra.single a (1 : ℚ)) * ψ (AddMonoidAlgebra.single b (1 : ℚ)) := by
    intro ψ a b
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
  have hone : ∀ ψ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ,
      ψ (AddMonoidAlgebra.single (0 : Fin n →₀ ℤ) (1 : ℚ)) = 1 := by
    intro ψ
    rw [← AddMonoidAlgebra.one_def, map_one]
  have hnat : ∀ (j : Fin n) (k : ℕ),
      φ (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) (1 : ℚ)) =
        φ' (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) (1 : ℚ)) := by
    intro j k
    induction k with
    | zero => simp only [Nat.cast_zero, Finsupp.single_zero, hone]
    | succ k ih =>
      rw [Nat.cast_succ, Finsupp.single_add, hmul, hmul, ih, h j]
  have hm : ∀ m : Fin n →₀ ℤ, φ (AddMonoidAlgebra.single m (1 : ℚ)) =
      φ' (AddMonoidAlgebra.single m (1 : ℚ)) := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => rw [hone, hone]
    | add f g hf hg => rw [hmul, hmul, hf, hg]
    | single j k =>
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · exact hnat j k
      · have e : ∀ ψ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ,
            ψ (AddMonoidAlgebra.single (Finsupp.single j (-(k : ℤ))) (1 : ℚ)) *
              ψ (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) (1 : ℚ)) = 1 := by
          intro ψ
          rw [← hmul, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, hone]
        have hne : φ' (AddMonoidAlgebra.single (Finsupp.single j (k : ℤ)) (1 : ℚ)) ≠ 0 :=
          fun h0 => by simpa [h0] using e φ'
        have e1 := e φ
        rw [hnat j k] at e1
        exact mul_right_cancel₀ hne (e1.trans (e φ').symm)
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => hm m)
  have hc : (φ.comp (AddMonoidAlgebra.singleZeroRingHom)) =
      (φ'.comp (AddMonoidAlgebra.singleZeroRingHom)) := RingHom.ext_rat _ _
  exact RingHom.congr_fun hc r

/-- A real point of the torus `𝔾_mⁿ` is determined by its coordinates. -/
theorem hom_ext_coordinateValue {p p' : Spec (.of ℝ) ⟶ standardTorus n}
    (h : ∀ j, standardTorus.coordinateValue p j = standardTorus.coordinateValue p' j) :
    p = p' := by
  apply ext_of_isAffine
  have h1 : ((Scheme.ΓSpecIso _).inv ≫ p.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom =
      ((Scheme.ΓSpecIso _).inv ≫ p'.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom :=
    ringHom_ext_x h
  have h2 : (Scheme.ΓSpecIso _).inv ≫ p.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom =
      (Scheme.ΓSpecIso _).inv ≫ p'.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom :=
    CommRingCat.hom_ext h1
  rwa [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] at h2

/-- The logarithmic coordinates in the identity chart are a bijection from the positive part of
the torus `𝔾_mⁿ` onto `ℝⁿ`. -/
theorem logCoordinates_tautAtlas_bijective :
    Function.Bijective ((tautAtlas n).logCoordinates ()) := by
  refine ⟨fun p p' h => Subtype.ext (hom_ext_coordinateValue fun j => ?_),
    fun y => ⟨expPoint y, funext (logCoordinates_expPoint y)⟩⟩
  have hj := congrFun h j
  rw [logCoordinates_tautAtlas, logCoordinates_tautAtlas] at hj
  exact Real.log_injOn_pos ((mem_positivePart_tautAtlas_iff p.1).mp p.2 j)
    ((mem_positivePart_tautAtlas_iff p'.1).mp p'.2 j) hj

/-- The logarithm of `2` is less than `1`. -/
theorem log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2 : ℝ) ≠ 1)
  linarith

/-- The real point `x = 2` of the torus `𝔾_m¹` is positive. -/
theorem pointAt_two_mem_positivePart :
    pointAt (fun _ : Fin 1 => Units.mk0 (2 : ℝ) two_ne_zero) ∈ (tautAtlas 1).positivePart :=
  (pointAt_mem_positivePart_iff _).mpr fun _ => by simp

/-- The logarithmic coordinate of the point `x = 2` of `𝔾_m¹` in the identity chart is
`log 2`. -/
theorem logCoordinates_pointAt_two :
    (tautAtlas 1).logCoordinates ()
      ⟨pointAt fun _ : Fin 1 => Units.mk0 (2 : ℝ) two_ne_zero, pointAt_two_mem_positivePart⟩ 0 =
        Real.log 2 := by
  rw [logCoordinates_tautAtlas]
  show Real.log (standardTorus.coordinateValue (pointAt _) 0) = Real.log 2
  rw [coordinateValue_pointAt, Units.val_mk0]

end StandardTorusAtlas
