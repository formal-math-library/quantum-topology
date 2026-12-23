/-
The determinant of a pretzel diagram with three bands.
-/
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.PretzelCode
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Montesinos.Small.Phase
import Canon.Bridge.Proofs.Knot.SliceDeterminant
import Canon.Knot.Pretzel

/-!
# The determinant of pretzel knots with three bands

The Kauffman bracket of a closed row is known in every ring.  At a primitive eighth root of unity
it gives `|V(-1)| = |a b + b c + c a|` for the pretzel diagram of `(a, b, c)`.  For a slice knot
this is an odd square, and as `a b + b c + c a` is `3` modulo `4` for odd parameters, it is minus
an odd square.

## Main results

* `Diagram.determinant_pretzel_three`
* `Knot.IsPretzel.exists_eq_neg_sq_of_isSlice`
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Diagram

open Canon Canon.UnorientedVirtualTangleDiagram Canon.RowBracket

/-- A row of vertical bands, none empty, has one code in the two parts of the library. -/
theorem isIso_rowCode_vertical {qs : List ℤ} (h : ∀ x ∈ qs, x ≠ 0) :
    (rowCode (qs.map fun x => [0, x])).numeratorClosure.IsIso (pretzel qs).toUnoriented := by
  have key : ∀ qs : List ℤ, (∀ x ∈ qs, x ≠ 0) →
      (rowCode (qs.map fun x => [0, x])).edge (Sum.inr 0) ≠ Sum.inr 3 ∧
        (rowCode (qs.map fun x => [0, x])).IsIso
          (((qs.map fun x => [0, x]).map Diagram.rationalTangle).foldr Diagram.tangleSum
            Diagram.zeroTangle).toUnoriented := by
    intro qs hqs
    induction qs with
    | nil => exact ⟨by decide, isIso_rationalTangleAux_toUnoriented false []⟩
    | cons x qs ih =>
      obtain ⟨hx, hqs⟩ := List.forall_mem_cons.1 hqs
      obtain ⟨h0, hi⟩ := ih hqs
      exact ⟨edge_sum_zero_ne (edge_rationalTangle_vertical_ne hx) h0,
        isIso_sum_tangleSum (isIso_rationalTangle_toUnoriented _) hi h0⟩
  exact isIso_numeratorClosure_toUnoriented (key qs h).2

/-- The bracket of a pretzel diagram is that of its row of vertical bands. -/
theorem kauffmanBracket_pretzel {qs : List ℤ} (h : ∀ x ∈ qs, x ≠ 0)
    (o : (pretzel qs).Orientation) :
    LinkPoly.kauffmanBracket (pretzel qs) =
      circleValue * value variableUnit (qs.map fun x => [0, x]) := by
  rw [← PD.kauffmanBracket_toLinkDiagram (pretzel qs) o,
    ((PD.isIso_toLinkDiagram_toUnoriented (pretzel qs) o).trans
      (isIso_rowCode_vertical h).symm).kauffmanBracket_eq, kauffmanBracket_rowCode]

/-- The fraction of the row of three vertical bands. -/
theorem abs_rowFraction_three (a b c : ℤ) :
    |(rowFraction [[0, a], [0, b], [0, c]]).1| = |a * b + b * c + c * a| := by
  simp only [rowFraction, List.foldr_cons, List.foldr_nil, Diagram.fraction]
  ring_nf

/-- **The determinant of the pretzel diagram of `(a, b, c)` is `|a b + b c + c a|`.** -/
theorem determinant_pretzel_three {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (o : (pretzel [a, b, c]).Orientation) :
    LinkPoly.determinant (pretzel [a, b, c]) o = ((|a * b + b * c + c * a| : ℤ) : ℝ) := by
  classical
  have hmem : ∀ x ∈ [a, b, c], x ≠ 0 := by simp [ha, hb, hc]
  have hu : ((isUnit_T (R := ℤ) 1).unit) = variableUnit := Units.ext (IsUnit.unit_spec _)
  have hcross : 0 < (pretzel [a, b, c]).numCrossings := by
    have hv : ∀ (p : Bool) (n : ℕ) (T : TangleB.PD 2 2),
        ((vTwist p)^[n] T).numCrossings = T.numCrossings + n := by
      intro p n
      induction n with
      | zero => intro T; rfl
      | succ n ih =>
        intro T
        rw [Function.iterate_succ_apply']
        show ((vTwist p)^[n] T).numCrossings + 1 = _
        rw [ih]
        rfl
    show 0 < ((vTwist (decide (0 < a)))^[a.natAbs] inftyTangle).numCrossings + _
    rw [hv]
    exact Nat.add_pos_left (Nat.add_pos_right _ (Int.natAbs_pos.2 ha)) _
  have hbr : LinkPoly.bracketAt variableUnit (pretzel [a, b, c]) =
      circleValue * value variableUnit ([a, b, c].map fun x => [0, x]) := by
    refine Eq.trans ?_ (kauffmanBracket_pretzel hmem o)
    rw [LinkPoly.kauffmanBracket, hu]
  have key := LinkPoly.delta_mul_jonesSum_eq_bracketSum variableUnit (variableUnit⁻¹ ^ 2) rfl (pretzel [a, b, c]) o
    (Or.inl hcross)
  have hJ : circleValue * LinkPoly.jonesAt (variableUnit⁻¹ ^ 2) (pretzel [a, b, c]) o =
      (((-variableUnit ^ 3) ^ (-(pretzel [a, b, c]).writhe o) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.bracketAt variableUnit (pretzel [a, b, c]) := by
    rw [← loop_variableUnit]
    exact key
  rw [hbr, mul_left_comm] at hJ
  have hJ' := mul_left_cancel₀ circleValue_ne_zero hJ
  have hA : Units.map (eval₂ (Int.castRingHom ℂ) zeta).toMonoidHom variableUnit = zeta := by
    ext
    show eval₂ (Int.castRingHom ℂ) zeta (T ((1 : ℕ) : ℤ)) = zeta
    rw [eval₂_T_n, pow_one]
  have hval := congrArg (eval₂ (Int.castRingHom ℂ) zeta) hJ'
  rw [map_mul, map_value, hA, value_zeta, LinkPoly.map_jonesAt] at hval
  have hx : Units.map ((eval₂ (Int.castRingHom ℂ) zeta : ℤ[T;T⁻¹] →+* ℂ) : ℤ[T;T⁻¹] →* ℂ)
      (variableUnit⁻¹ ^ 2) =
        Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) := by
    rw [map_pow, map_inv]
    erw [hA]
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow, zeta_sq, Complex.inv_I,
      Units.val_mk0]
  rw [hx] at hval
  have hjones : eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
      (LinkPoly.jones (pretzel [a, b, c]) o) =
        LinkPoly.jonesAt (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)) (pretzel [a, b, c]) o := by
    rw [LinkPoly.jones, LinkPoly.map_jonesAt]
    congr 1
    ext
    simp
  unfold LinkPoly.determinant
  rw [hjones, hval]
  have hunit : ∀ k : ℤ, ∀ u : ℤ[T;T⁻¹]ˣ, u = -variableUnit ^ 3 →
      ‖eval₂ (Int.castRingHom ℂ) zeta ((u ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])‖ = 1 := by
    intro k u hu
    subst hu
    have e : Units.map (eval₂ (Int.castRingHom ℂ) zeta).toMonoidHom (-variableUnit ^ 3) =
        zeta⁻¹ := by
      rw [← neg_zeta_pow_three]
      ext
      rw [Units.coe_map, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_pow_eq_pow_val]
      show eval₂ (Int.castRingHom ℂ) zeta (-(T 1) ^ 3) = _
      rw [map_neg, map_pow, eval₂_T, zpow_one]
    show ‖((Units.map (eval₂ (Int.castRingHom ℂ) zeta).toMonoidHom
      ((-variableUnit ^ 3) ^ k) : ℂˣ) : ℂ)‖ = 1
    rw [map_zpow, e, inv_zpow']
    exact norm_zetaPow _
  rw [norm_mul, hunit _ _ rfl, one_mul, norm_mul, norm_mul, norm_zetaPow, Complex.norm_I, one_mul,
    one_mul, Complex.norm_intCast, ← Int.cast_abs]
  exact congrArg _ (abs_rowFraction_three a b c)

end Diagram

namespace Knot

variable {a b c : ℤ} {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A slice pretzel knot with three odd parameters has `a b + b c + c a` minus an odd square. -/
theorem IsPretzel.exists_eq_neg_sq_of_isSlice (h : IsPretzel [a, b, c] K) (ha : Odd a) (hb : Odd b)
    (hc : Odd c) (hK : IsSlice K) : ∃ m : ℤ, Odd m ∧ a * b + b * c + c * a = -m ^ 2 := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨m, hm, hdet⟩ := hK.exists_determinant_eq_sq ho
  have hne : ∀ {x : ℤ}, Odd x → x ≠ 0 := fun hx h0 => by simp [h0] at hx
  rw [Diagram.determinant_pretzel_three (hne ha) (hne hb) (hne hc) o, Int.cast_inj] at hdet
  refine ⟨m, hm, ?_⟩
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  obtain ⟨w, rfl⟩ := hc
  obtain ⟨k, rfl⟩ := hm
  rcases abs_choice ((2 * u + 1) * (2 * v + 1) + (2 * v + 1) * (2 * w + 1) +
    (2 * w + 1) * (2 * u + 1)) with h | h <;> rw [h] at hdet
  · exfalso
    have h4 : (4 : ℤ) ∣ 2 := ⟨k * k + k - (u * v + v * w + w * u + u + v + w), by
      linarith [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]⟩
    norm_num at h4
  · linarith

end Knot
