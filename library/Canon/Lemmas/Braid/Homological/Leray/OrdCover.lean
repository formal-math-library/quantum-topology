import Canon.Lemmas.Braid.Homological.PairOrder

/-!
# The Lawrence–Krammer cover in ordered coordinates

A point `(c, u, v)` of the cover `Braid.LKCover P` singles out an order of the two points of the
configuration `c = {x, y}`: the one with `x - y = exp (v / 2)`.  So the cover is homeomorphic to
the space of quadruples `(x, y, u, w)` of complex numbers with `x`, `y` in the closed unit disc,
`exp u = ∏ (x - p) (y - p)` and `exp w = x - y`, a subspace of `ℂ⁴`.  In these coordinates the
covering transformation `q` adds `2 π i` to `u`, and `t` exchanges `x` and `y` and adds `π i` to
`w`.  The punctures are given here as a family `p : Fin n → ℝ` of real numbers.

## Main definitions and results

* `Braid.Leray.OrdCover p`: the space of quadruples.
* `Braid.Leray.OrdCover.shiftQ`, `Braid.Leray.OrdCover.shiftT`: the two covering
  transformations.
* `Braid.Leray.OrdCover.homeomorphLKCover`: the homeomorphism with `Braid.LKCover P` when the
  punctures `P` are the numbers `p j`; `homeomorphLKCover_shiftQ`, `homeomorphLKCover_shiftT`:
  it carries the two maps above to the covering transformations `q` and `t`.
-/

namespace Braid

namespace Leray

open Complex

/-- The Lawrence–Krammer cover in ordered coordinates, for the real punctures `p j`: the
quadruples `(x, y, u, w)` of complex numbers with `x` and `y` in the closed unit disc,
`exp u = ∏ j, (x - p j) (y - p j)` and `exp w = x - y`. -/
noncomputable def OrdCover {n : ℕ} (p : Fin n → ℝ) : Type :=
  {z : ℂ × ℂ × ℂ × ℂ // ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 ∧
    exp z.2.2.1 = ∏ j, ((z.1 - p j) * (z.2.1 - p j)) ∧ exp z.2.2.2 = z.1 - z.2.1}

namespace OrdCover

variable {n : ℕ} {p : Fin n → ℝ}

/-- The quadruples carry the topology of a subspace of `ℂ⁴`. -/
noncomputable instance : TopologicalSpace (OrdCover p) :=
  instTopologicalSpaceSubtype

/-- The first point of a quadruple. -/
noncomputable def fst (z : OrdCover p) : ℂ :=
  z.1.1

/-- The second point of a quadruple. -/
noncomputable def snd (z : OrdCover p) : ℂ :=
  z.1.2.1

/-- The logarithm of the product over the punctures. -/
noncomputable def logProd (z : OrdCover p) : ℂ :=
  z.1.2.2.1

/-- The logarithm of the difference of the two points. -/
noncomputable def logDiff (z : OrdCover p) : ℂ :=
  z.1.2.2.2

/-- The first point of a quadruple depends continuously on the quadruple. -/
theorem continuous_fst : Continuous (fst : OrdCover p → ℂ) :=
  _root_.continuous_fst.comp continuous_subtype_val

/-- The second point of a quadruple depends continuously on the quadruple. -/
theorem continuous_snd : Continuous (snd : OrdCover p → ℂ) :=
  _root_.continuous_fst.comp (_root_.continuous_snd.comp continuous_subtype_val)

/-- The logarithm of the product over the punctures is a continuous function on the cover. -/
theorem continuous_logProd : Continuous (logProd : OrdCover p → ℂ) :=
  _root_.continuous_fst.comp
    (_root_.continuous_snd.comp (_root_.continuous_snd.comp continuous_subtype_val))

/-- The logarithm of the difference of the two points is a continuous function on the cover. -/
theorem continuous_logDiff : Continuous (logDiff : OrdCover p → ℂ) :=
  _root_.continuous_snd.comp
    (_root_.continuous_snd.comp (_root_.continuous_snd.comp continuous_subtype_val))

/-- The first point of a quadruple lies in the closed unit disc. -/
theorem norm_fst_le (z : OrdCover p) : ‖z.fst‖ ≤ 1 :=
  z.2.1

/-- The second point of a quadruple lies in the closed unit disc. -/
theorem norm_snd_le (z : OrdCover p) : ‖z.snd‖ ≤ 1 :=
  z.2.2.1

/-- The exponential of the third entry of a quadruple `(x, y, u, w)` is the product of the numbers
`(x - p j) * (y - p j)` over the punctures. -/
theorem exp_logProd (z : OrdCover p) :
    exp z.logProd = ∏ j, ((z.fst - p j) * (z.snd - p j)) :=
  z.2.2.2.1

/-- The exponential of the fourth entry of a quadruple is the difference of its two points. -/
theorem exp_logDiff (z : OrdCover p) : exp z.logDiff = z.fst - z.snd :=
  z.2.2.2.2

/-- Two quadruples with the same four entries are equal. -/
theorem ext {z z' : OrdCover p} (h1 : z.fst = z'.fst) (h2 : z.snd = z'.snd)
    (h3 : z.logProd = z'.logProd) (h4 : z.logDiff = z'.logDiff) : z = z' :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))

/-- The quadruple with given entries. -/
noncomputable def mk (x y u w : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hu : exp u = ∏ j, ((x - p j) * (y - p j))) (hw : exp w = x - y) : OrdCover p :=
  ⟨(x, y, u, w), hx, hy, hu, hw⟩

/-- A family of quadruples is continuous when its four entries are. -/
theorem continuous_mk {T : Type*} [TopologicalSpace T] {x y u w : T → ℂ} (hx : Continuous x)
    (hy : Continuous y) (hu : Continuous u) (hw : Continuous w) (h1 : ∀ t, ‖x t‖ ≤ 1)
    (h2 : ∀ t, ‖y t‖ ≤ 1) (h3 : ∀ t, exp (u t) = ∏ j, ((x t - p j) * (y t - p j)))
    (h4 : ∀ t, exp (w t) = x t - y t) :
    Continuous fun t => (mk (x t) (y t) (u t) (w t) (h1 t) (h2 t) (h3 t) (h4 t) : OrdCover p) :=
  (hx.prodMk (hy.prodMk (hu.prodMk hw))).subtype_mk _

/-- The first point of a quadruple is not a puncture. -/
theorem fst_ne (z : OrdCover p) (j : Fin n) : z.fst ≠ p j := by
  intro h
  have h0 := z.exp_logProd
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, sub_self, zero_mul])] at h0
  exact exp_ne_zero _ h0

/-- The second point of a quadruple is not a puncture. -/
theorem snd_ne (z : OrdCover p) (j : Fin n) : z.snd ≠ p j := by
  intro h
  have h0 := z.exp_logProd
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, sub_self, mul_zero])] at h0
  exact exp_ne_zero _ h0

/-- The two points of a quadruple are distinct. -/
theorem fst_ne_snd (z : OrdCover p) : z.fst ≠ z.snd := by
  intro h
  have h0 := z.exp_logDiff
  rw [h, sub_self] at h0
  exact exp_ne_zero _ h0

/-- The covering transformation `q` in ordered coordinates: it adds `2 π i` to the logarithm of
the product. -/
noncomputable def shiftQ (z : OrdCover p) : OrdCover p :=
  mk z.fst z.snd (z.logProd + 2 * Real.pi * I) z.logDiff z.norm_fst_le z.norm_snd_le
    (by rw [exp_add, exp_two_pi_mul_I, mul_one]; exact z.exp_logProd) z.exp_logDiff

/-- The covering transformation `t` in ordered coordinates: it exchanges the two points and
adds `π i` to the logarithm of the difference. -/
noncomputable def shiftT (z : OrdCover p) : OrdCover p :=
  mk z.snd z.fst z.logProd (z.logDiff + Real.pi * I) z.norm_snd_le z.norm_fst_le
    (by rw [z.exp_logProd]; exact Finset.prod_congr rfl fun j _ => mul_comm _ _)
    (by rw [exp_add, exp_pi_mul_I, z.exp_logDiff]; ring)

/-- The covering transformation `q` is continuous in ordered coordinates. -/
theorem continuous_shiftQ : Continuous (shiftQ : OrdCover p → OrdCover p) :=
  continuous_mk continuous_fst continuous_snd (continuous_logProd.add continuous_const)
    continuous_logDiff _ _ _ _

/-- The covering transformation `t` is continuous in ordered coordinates. -/
theorem continuous_shiftT : Continuous (shiftT : OrdCover p → OrdCover p) :=
  continuous_mk continuous_snd continuous_fst continuous_logProd
    (continuous_logDiff.add continuous_const) _ _ _ _

end OrdCover

/-- The real numbers `p j` enumerate the punctures `P` without repetition. -/
def Enumerates {n : ℕ} (P : Finset (Metric.ball (0 : ℂ) 1)) (p : Fin n → ℝ) : Prop :=
  Function.Injective p ∧ ∀ w : ℂ, w ∈ punctures P ↔ ∃ j, (p j : ℂ) = w

namespace Enumerates

variable {n : ℕ} {P : Finset (Metric.ball (0 : ℂ) 1)} {p : Fin n → ℝ}

/-- A product over the punctures is the product over their enumeration. -/
theorem prod_eq (h : Enumerates P p) (g : ℂ → ℂ) : ∏ q ∈ P, g (q : ℂ) = ∏ j, g (p j) := by
  classical
  have himg : P.image (fun q : Metric.ball (0 : ℂ) 1 => (q : ℂ)) =
      Finset.univ.image fun j : Fin n => (p j : ℂ) := by
    ext w
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨j, hj⟩ := (h.2 q).1 ⟨q, hq, rfl⟩
      exact ⟨j, Finset.mem_univ j, hj⟩
    · rintro ⟨j, -, rfl⟩
      obtain ⟨q, hq, hqj⟩ := (h.2 (p j)).2 ⟨j, rfl⟩
      exact ⟨q, hq, hqj⟩
  calc ∏ q ∈ P, g (q : ℂ) = ∏ w ∈ P.image (fun q : Metric.ball (0 : ℂ) 1 => (q : ℂ)), g w :=
        (Finset.prod_image fun a _ b _ hab => Subtype.ext hab).symm
    _ = ∏ w ∈ Finset.univ.image fun j : Fin n => (p j : ℂ), g w := by rw [himg]
    _ = ∏ j, g (p j) :=
        Finset.prod_image fun a _ b _ hab => h.1 (Complex.ofReal_injective hab)

/-- A complex number that is none of the `p j` is not a puncture. -/
theorem not_mem_punctures (h : Enumerates P p) {w : ℂ} (hw : ∀ j, w ≠ p j) :
    w ∉ punctures P := fun hmem => by
  obtain ⟨j, hj⟩ := (h.2 w).1 hmem
  exact hw j hj.symm

end Enumerates

namespace OrdCover

variable {n : ℕ} {P : Finset (Metric.ball (0 : ℂ) 1)} {p : Fin n → ℝ}

/-- The two points singled out by a point of the cover form an ordered pair that represents the
configuration under it. -/
theorem exists_rep (e : LKCover P) : ∃ w : orderedConfig P,
    Quotient.mk (swapSetoid P) w = e.1.1 ∧ LKCover.firstPt P e = w.1.1 ∧
      LKCover.secondPt P e = w.1.2 := by
  obtain ⟨⟨c, u, v⟩, h1, h2⟩ := e
  induction c using Quotient.inductionOn with
  | _ w =>
    have h2' : exp v = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := h2
    have h3 : exp (v / 2) ^ 2 = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := by
      rw [← h2', ← exp_nat_mul]
      congr 1
      push_cast
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · refine ⟨w, rfl, ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
    · refine ⟨⟨Prod.swap w.1, w.2.2.1, w.2.1, fun h' => w.2.2.2 h'.symm⟩,
        Quotient.sound (Or.inr rfl), ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring

/-- The point of the cover `LKCover P` given by a quadruple. -/
noncomputable def toLKCover (h : Enumerates P p) (z : OrdCover p) : LKCover P :=
  ⟨(PairConfig.mk P ⟨z.fst, mem_closedBall_zero_iff.2 z.norm_fst_le⟩
      ⟨z.snd, mem_closedBall_zero_iff.2 z.norm_snd_le⟩ (h.not_mem_punctures z.fst_ne)
      (h.not_mem_punctures z.snd_ne) fun hxy => z.fst_ne_snd (congrArg Subtype.val hxy),
      z.logProd, 2 * z.logDiff), by
    show exp z.logProd = ∏ q ∈ P, ((z.fst - (q : ℂ)) * (z.snd - (q : ℂ)))
    rw [z.exp_logProd, h.prod_eq fun w => (z.fst - w) * (z.snd - w)], by
    show exp (2 * z.logDiff) = (z.fst - z.snd) ^ 2
    rw [← z.exp_logDiff, ← exp_nat_mul]
    norm_num⟩

/-- The quadruple given by a point of the cover `LKCover P`. -/
noncomputable def ofLKCover (h : Enumerates P p) (e : LKCover P) : OrdCover p :=
  mk (LKCover.firstPt P e) (LKCover.secondPt P e) e.1.2.1 (e.1.2.2 / 2)
    (by
      obtain ⟨w, -, h1, -⟩ := exists_rep e
      rw [h1]
      exact mem_closedBall_zero_iff.1 w.1.1.2)
    (by
      obtain ⟨w, -, -, h2⟩ := exists_rep e
      rw [h2]
      exact mem_closedBall_zero_iff.1 w.1.2.2)
    (by
      obtain ⟨w, h0, h1, h2⟩ := exists_rep e
      have h3 : exp e.1.2.1 = PairConfig.punctureProd P e.1.1 := e.2.1
      rw [h3, ← h0, h1, h2, ← h.prod_eq fun v => ((w.1.1 : ℂ) - v) * ((w.1.2 : ℂ) - v)]
      rfl)
    (by
      show exp (e.1.2.2 / 2) = (PairConfig.pairSum P e.1.1 + exp (e.1.2.2 / 2)) / 2 -
        (PairConfig.pairSum P e.1.1 - exp (e.1.2.2 / 2)) / 2
      ring)

/-- The map from the quadruples to the cover `LKCover P` is continuous. -/
theorem continuous_toLKCover (h : Enumerates P p) : Continuous (toLKCover h : OrdCover p → _) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ (continuous_logProd.prodMk (continuous_const.mul continuous_logDiff))
  exact continuous_quotient_mk'.comp
    (((continuous_fst.subtype_mk _).prodMk (continuous_snd.subtype_mk _)).subtype_mk _)

/-- The map from the cover `LKCover P` to the quadruples is continuous. -/
theorem continuous_ofLKCover (h : Enumerates P p) : Continuous (ofLKCover h : _ → OrdCover p) := by
  have h0 : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  exact continuous_mk (LKCover.continuous_firstPt P) (LKCover.continuous_secondPt P)
    (_root_.continuous_fst.comp (_root_.continuous_snd.comp h0))
    ((_root_.continuous_snd.comp (_root_.continuous_snd.comp h0)).div_const 2) _ _ _ _

/-- The quadruple of the point of the cover `LKCover P` given by a quadruple is that quadruple. -/
theorem ofLKCover_toLKCover (h : Enumerates P p) (z : OrdCover p) :
    ofLKCover h (toLKCover h z) = z := by
  have hs : exp (2 * z.logDiff / 2) = z.fst - z.snd := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0), z.exp_logDiff]
  refine ext ?_ ?_ rfl ?_
  · show (z.fst + z.snd + exp (2 * z.logDiff / 2)) / 2 = z.fst
    rw [hs]
    ring
  · show (z.fst + z.snd - exp (2 * z.logDiff / 2)) / 2 = z.snd
    rw [hs]
    ring
  · show 2 * z.logDiff / 2 = z.logDiff
    exact mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)

/-- The point of the cover `LKCover P` given by the quadruple of a point is that point. -/
theorem toLKCover_ofLKCover (h : Enumerates P p) (e : LKCover P) :
    toLKCover h (ofLKCover h e) = e := by
  obtain ⟨w, h0, h1, h2⟩ := exists_rep e
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · rw [← h0]
    show Quotient.mk (swapSetoid P) _ = Quotient.mk (swapSetoid P) w
    congr 1
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · show 2 * (e.1.2.2 / 2) = e.1.2.2
    ring

/-- The homeomorphism between the ordered coordinates and the cover `LKCover P`, when the
numbers `p j` enumerate the punctures `P`. -/
noncomputable def homeomorphLKCover (h : Enumerates P p) : OrdCover p ≃ₜ LKCover P where
  toFun := toLKCover h
  invFun := ofLKCover h
  left_inv := ofLKCover_toLKCover h
  right_inv := toLKCover_ofLKCover h
  continuous_toFun := continuous_toLKCover h
  continuous_invFun := continuous_ofLKCover h

/-- The homeomorphism carries the map `shiftQ` to the covering transformation `q`. -/
theorem homeomorphLKCover_shiftQ (h : Enumerates P p) (z : OrdCover p) :
    homeomorphLKCover h z.shiftQ =
      LKCover.deck P (Multiplicative.ofAdd (1, 0)) (homeomorphLKCover h z) := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show z.logProd + 2 * Real.pi * I = z.logProd + ((1 : ℤ) : ℂ) * (2 * Real.pi * I)
    push_cast
    ring
  · show 2 * z.logDiff = 2 * z.logDiff + ((0 : ℤ) : ℂ) * (2 * Real.pi * I)
    push_cast
    ring

/-- The homeomorphism carries the map `shiftT` to the covering transformation `t`. -/
theorem homeomorphLKCover_shiftT (h : Enumerates P p) (z : OrdCover p) :
    homeomorphLKCover h z.shiftT =
      LKCover.deck P (Multiplicative.ofAdd (0, 1)) (homeomorphLKCover h z) := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Quotient.sound (Or.inr rfl)
  · show z.logProd = z.logProd + ((0 : ℤ) : ℂ) * (2 * Real.pi * I)
    push_cast
    ring
  · show 2 * (z.logDiff + Real.pi * I) = 2 * z.logDiff + ((1 : ℤ) : ℂ) * (2 * Real.pi * I)
    push_cast
    ring

end OrdCover

end Leray

end Braid
