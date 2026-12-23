import Canon.Lemmas.ExtendedBloch.Decorated.Values
import Canon.RingTheory.KTheory.PreBloch
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The pre-Bloch group as a target of decorated values

The symbol of a shape, put equal to zero at `0` and `1`, kills the five-term relations, so it
descends to decorated chains. The cross ratio of four points of `ℂ ∪ {∞}` is the ratio of
determinants of any vectors over them. The wedge `z ∧ (1 - z)` is the wedge of exponentials of the
log parameters of any flattening.

## Main results

* `DecoratedSimplex.symbolOrZero_fiveTerm`
* `DecoratedSimplex.shape_eq_crossRatio`
* `DecoratedSimplex.nu_symbolOrZero`
-/

noncomputable section

open Complex CrossRatioCocycle RogersSheets Additive
open scoped Real

namespace DecoratedSimplex

/-- The point of the Riemann sphere on the line of a vector. -/
def pointOf (v : ℂ × ℂ) : OnePoint ℂ :=
  if v.2 = 0 then OnePoint.infty else ((v.1 / v.2 : ℂ) : OnePoint ℂ)

/-- A nonzero vector is a multiple of the coordinates of its point. -/
theorem exists_smul_coord {v : ℂ × ℂ} (hv : v ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ v = r • PreBloch.coord (pointOf v) := by
  by_cases h : v.2 = 0
  · refine ⟨v.1, fun h1 => hv (Prod.ext h1 h), ?_⟩
    simp only [pointOf, if_pos h, PreBloch.coord]
    ext <;> simp [h]
  · refine ⟨v.2, h, ?_⟩
    simp only [pointOf, if_neg h, PreBloch.coord]
    ext <;> simp [mul_div_cancel₀, h]

/-- The coordinates of a point are not zero. -/
theorem coord_ne_zero (a : OnePoint ℂ) : PreBloch.coord a ≠ 0 := by
  induction a using OnePoint.rec <;> simp [PreBloch.coord]

/-- The point of the coordinates of a point is the point. -/
theorem pointOf_coord (a : OnePoint ℂ) : pointOf (PreBloch.coord a) = a := by
  induction a using OnePoint.rec <;> simp [pointOf, PreBloch.coord]

/-- Proportional vectors have the same point. -/
theorem pointOf_smul {r : ℂ} (hr : r ≠ 0) (v : ℂ × ℂ) : pointOf (r • v) = pointOf v := by
  simp [pointOf, hr, mul_div_mul_left]

/-- The determinant of coordinates. -/
theorem det_eq_area (a b : OnePoint ℂ) :
    PreBloch.det a b = area (PreBloch.coord a) (PreBloch.coord b) :=
  rfl

/-- The cross ratio of four points is the ratio of determinants of their coordinates. -/
theorem crossRatio_eq_ratio (a b c d : OnePoint ℂ) :
    PreBloch.crossRatio a b c d = ratio (PreBloch.coord a) (PreBloch.coord b) (PreBloch.coord c)
      (PreBloch.coord d) := by
  simp only [PreBloch.crossRatio, det_eq_area, ratio]
  rw [area_swap (PreBloch.coord d), area_swap (PreBloch.coord c), area_swap (PreBloch.coord d),
    area_swap (PreBloch.coord c) (PreBloch.coord a)]
  ring

/-- The points of independent vectors differ. -/
theorem pointOf_ne {u v : ℂ × ℂ} (h : area u v ≠ 0) : pointOf u ≠ pointOf v := by
  have hu : u ≠ 0 := fun h0 => h (by simp [h0, area])
  have hv : v ≠ 0 := fun h0 => h (by simp [h0, area])
  obtain ⟨r, hr, hru⟩ := exists_smul_coord hu
  obtain ⟨s, hs, hsv⟩ := exists_smul_coord hv
  intro he
  apply h
  rw [hru, hsv, he, area_smul_smul]
  simp [area, mul_comm]

namespace Simplex

/-- The shape is the cross ratio of the four points. -/
theorem shape_eq_crossRatio (σ : Simplex 4) :
    σ.shape = PreBloch.crossRatio (pointOf (σ.vertex 0).rep) (pointOf (σ.vertex 1).rep)
      (pointOf (σ.vertex 2).rep) (pointOf (σ.vertex 3).rep) := by
  rw [crossRatio_eq_ratio]
  exact σ.shape_eq_ratio (fun i => PreBloch.coord (pointOf (σ.vertex i).rep)) fun i =>
    exists_smul_coord (σ.vertex i).rep_ne_zero

/-- The four points are distinct. -/
theorem injective_pointOf (σ : Simplex 4) :
    Function.Injective fun i => pointOf (σ.vertex i).rep := fun i j h => by
  by_contra hij
  exact pointOf_ne (σ.area_ne_zero hij) h

end Simplex

/-- The symbol of a number in the pre-Bloch group, zero at `0` and `1`. -/
def symbolOrZero (z : ℂ) : PreBloch.Group :=
  if h : z ≠ 0 ∧ z ≠ 1 then PreBloch.Group.symbol ⟨z, h⟩ else 0

/-- The symbol of the shape of four distinct points. -/
theorem symbolOrZero_shape (x : Fin 4 → OnePoint ℂ) (hx : Function.Injective x) :
    symbolOrZero (PreBloch.crossRatio (x 0) (x 1) (x 2) (x 3)) =
      PreBloch.Group.symbol (PreBloch.shape x hx) :=
  dif_pos (PreBloch.shape x hx).2

/-- The symbol kills the five-term relations in cross ratio form. -/
theorem fiveTermZero_symbolOrZero : FiveTermZero symbolOrZero := by
  intro a b c d e h h' hde
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := h
  obtain ⟨-, -, hae, -, hbe, hce⟩ := h'
  set u : Fin 5 → ℂ × ℂ := ![a, b, c, d, e] with hu
  have hu0 : ∀ i j : Fin 5, i < j → area (u i) (u j) ≠ 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simpa [hu] using (by assumption)
  set x : Fin 5 → OnePoint ℂ := fun i => pointOf (u i)
  have hx : Function.Injective x := fun i j hij => by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (pointOf_ne (hu0 i j h))
    · exact h
    · exact absurd hij.symm (pointOf_ne (hu0 j i h))
  have hne : ∀ i, u i ≠ 0 := fun i h0 => by
    obtain ⟨j, hj⟩ := exists_ne i
    rcases lt_or_gt_of_ne hj with h | h
    · exact hu0 j i h (by rw [h0]; simp [area])
    · exact hu0 i j h (by rw [h0]; simp [area])
  have hs : ∀ k l m n : Fin 5, ratio (u k) (u l) (u m) (u n) =
      PreBloch.crossRatio (x k) (x l) (x m) (x n) := fun k l m n => by
    obtain ⟨r, hr, hrk⟩ := exists_smul_coord (hne k)
    obtain ⟨s, hs, hsl⟩ := exists_smul_coord (hne l)
    obtain ⟨t, ht, htm⟩ := exists_smul_coord (hne m)
    obtain ⟨w, hw, hwn⟩ := exists_smul_coord (hne n)
    rw [crossRatio_eq_ratio]
    conv_lhs => rw [hrk, hsl, htm, hwn, ratio_smul _ _ _ _ hr hs ht hw]
  have hrel : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • PreBloch.Group.symbol
      (PreBloch.shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective)) = 0 := by
    simp only [PreBloch.Group.symbol, ← map_zsmul, ← map_sum]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, hx, rfl⟩)
  simp only [← symbolOrZero_shape, Function.comp_apply, ← hs, Fin.sum_univ_five] at hrel
  simp [hu, Fin.succAbove] at hrel
  rw [← hrel]
  abel

/-- The symbol kills the lifted five-term relations. -/
theorem symbolOrZero_fiveTerm (x : Fin 5 → ℂ) (p q : Fin 5 → ℤ) (h : IsFiveTerm x p q) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • symbolOrZero (x i) = 0 := by
  obtain ⟨⟨a, b, ha0, ha1, hb0, hb1, hab, hx⟩, -⟩ := h
  have := suslin_of_fiveTermZero symbolOrZero fiveTermZero_symbolOrZero ha0 ha1 hb0 hb1 hab
  simp [Fin.sum_univ_five, hx]
  rw [← this]
  abel

/-- The exponential as a homomorphism to the units. -/
def expUnit : ℂ →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun w => ofMul (Units.mk0 (exp w) (exp_ne_zero w))) fun a b => by
    rw [← ofMul_mul]
    exact congrArg _ (Units.ext (exp_add a b))

/-- The wedge of two units, written additively. -/
def unitWedge : Additive ℂˣ →+ Additive ℂˣ →+ ⋀[ℤ]^2 (Additive ℂˣ) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => exteriorPower.ιMulti ℤ 2 ![a, b])
    fun b b' => Subtype.ext (by simp [Matrix.vecTail, mul_add]))
    fun a a' => AddMonoidHom.ext fun b => Subtype.ext (by simp [Matrix.vecTail, add_mul])

/-- The wedge of two units evaluated. -/
theorem unitWedge_apply (a b : Additive ℂˣ) :
    unitWedge a b = exteriorPower.ιMulti ℤ 2 ![a, b] :=
  rfl

/-- The wedge of a unit with itself vanishes. -/
theorem unitWedge_self (a : Additive ℂˣ) : unitWedge a a = 0 :=
  Subtype.ext (by simp [unitWedge_apply, Matrix.vecTail])

/-- The wedge of the exponentials of two complex numbers. -/
def expWedge : ℂ →+ ℂ →+ ⋀[ℤ]^2 (Additive ℂˣ) :=
  AddMonoidHom.mk' (fun a => (unitWedge (expUnit a)).comp expUnit) fun a b => by
    ext1 c; simp

/-- The wedge of exponentials is alternating. -/
theorem expWedge_self (a : ℂ) : expWedge a a = 0 :=
  unitWedge_self _

/-- **`ν` of a symbol through the log parameters of any flattening.** -/
theorem nu_symbolOrZero {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (p q : ℤ) :
    PreBloch.nu (symbolOrZero z) = (-2 : ℤ) • expWedge (flatFst z p) (flatSnd z q) := by
  set a : Additive ℂˣ := ofMul (Units.mk0 z hz0)
  set b : Additive ℂˣ := ofMul (Units.mk0 (1 - z) (sub_ne_zero.2 hz1.symm))
  set η : Additive ℂˣ := ofMul (-1 : ℂˣ)
  have hη : ∀ y, unitWedge η y = 0 ∧ unitWedge y η = 0 := fun y => by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul y : ℂˣ) : ℂ) two_pos
    have hr0 : r ≠ 0 := fun h => Units.ne_zero (Additive.toMul y : ℂˣ) (by simp [← hr, h])
    have hy : y = ofMul (Units.mk0 r hr0) + ofMul (Units.mk0 r hr0) := by
      rw [← ofMul_mul]
      exact congrArg Additive.ofMul (Units.ext (hr.symm.trans (sq r)))
    have h2 : η + η = 0 := by
      rw [← ofMul_mul]
      simp
    constructor
    · rw [hy, map_add, ← AddMonoidHom.add_apply, ← map_add, h2, map_zero, AddMonoidHom.zero_apply]
    · rw [hy, map_add, AddMonoidHom.add_apply, ← map_add, h2, map_zero]
  have hpi : expUnit (π * I) = η := congrArg Additive.ofMul (Units.ext exp_pi_mul_I)
  have hfst : expUnit (flatFst z p) = a + p • η := by
    have hl : expUnit (log z) = a := congrArg Additive.ofMul (Units.ext (exp_log hz0))
    rw [flatFst, mul_assoc, ← zsmul_eq_mul, map_add, map_zsmul, hpi, hl]
  have hsnd : expUnit (flatSnd z q) = -b + q • η := by
    have hl : expUnit (log (1 - z)) = b :=
      congrArg Additive.ofMul (Units.ext (exp_log (sub_ne_zero.2 hz1.symm)))
    rw [flatSnd, mul_assoc, ← zsmul_eq_mul, map_add, map_neg, map_zsmul, hpi, hl]
  have hw : expWedge (flatFst z p) (flatSnd z q) = -unitWedge a b := by
    show unitWedge (expUnit (flatFst z p)) (expUnit (flatSnd z q)) = _
    rw [hfst, hsnd]
    simp [(hη _).1, (hη _).2]
  rw [hw, symbolOrZero, dif_pos ⟨hz0, hz1⟩]
  simp [PreBloch.nu, PreBloch.Group.symbol, PreBloch.Shape.units, unitWedge_apply, a, b]

end DecoratedSimplex

end
