import Canon.Bridge.Proofs.Knot.LongKnot.Closure
import Canon.GaussDiagram.Formula.LongKnot

/-!
# Long knots and knots in the sphere

Both ends of a long knot run to infinity along one line, so its one-point compactification is a
closed curve in the 3-sphere.  Isotopy classes of long knots and of closed curves are in bijection
by it.  The inversion `Canon.Tie.inversion`, which is followed by a reflection, preserves the
orientation of the sphere and exchanges `0` and `∞`; through it the closure of a long knot that
misses the origin is a knot in `ℝ³`.

## Main results

* `Checks.LongKnots.isotopic_iff`: two long knots are isotopic exactly when smooth curves that
  agree with the line outside one ball join them.
* `Checks.LongKnots.existsUnique_equiv_knotType`: the correspondence.
-/

open Canon Canon.Tie Set Function Filter
open scoped ContDiff Topology

namespace Checks.LongKnots

/-- The fixed line of long knots is the first axis. -/
theorem line_eq_axis (t : ℝ) : Knot.LongKnot.line t = axis t := by
  ext i
  fin_cases i <;> simp [Knot.LongKnot.line, axis]

/-- The curve of a long knot keeps within a ball until it follows the axis. -/
theorem exists_isLongKnot (K : Knot.LongKnot) : ∃ R, IsLongKnot R K := by
  obtain ⟨R, hR⟩ := K.eq_line'
  obtain ⟨R', -, h⟩ := exists_radius (L := fun _ => K) (K.contDiff'.comp contDiff_snd)
    (fun _ s hs => (hR s hs).trans (line_eq_axis s)) (fun _ _ => K.deriv_ne_zero')
    fun _ _ => K.injective'
  exact ⟨R', h 0 (left_mem_Icc.2 zero_le_one)⟩

/-- A curve that follows the axis outside a ball is a long knot. -/
def ofIsLongKnot {R : ℝ} {ℓ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLongKnot R ℓ) :
    Knot.LongKnot where
  toFun := ℓ
  contDiff' := h.smooth
  deriv_ne_zero' := h.deriv_ne_zero
  injective' := h.injective
  eq_line' := ⟨R, fun t ht => (h.eq_axis t ht).trans (line_eq_axis t).symm⟩

/-- Isotopy of long knots is isotopy through curves that follow the axis outside one ball. -/
theorem isotopic_iff (K K' : Knot.LongKnot) : K.Isotopic K' ↔ IsLongIsotopic K K' := by
  constructor
  · rintro ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩
    exact IsLongIsotopic.of_family (L := fun u => F u) hF
      (fun u s hs => (hR u s hs).trans (line_eq_axis s)) (fun u _ => (F u).deriv_ne_zero')
      fun u _ => (F u).injective'
  · rintro ⟨R, L, hL, hlong, h0, h1⟩
    exact ⟨fun u => ofIsLongKnot (hlong u), hL,
      ⟨R, fun u t ht => ((hlong u).eq_axis t ht).trans (line_eq_axis t).symm⟩,
      Knot.LongKnot.ext fun t => congrFun h0 t, Knot.LongKnot.ext fun t => congrFun h1 t⟩

/-- A knot that is a long knot with the point at infinity, seen through the inversion. -/
theorem exists_isClear {K : Knot.LongKnot} {N : Canon.Knot}
    (h : ∀ s, N.curve (turn s) = inversion (K s)) :
    ∃ W, IsClear N .refl 0 W ∧ longFun N .refl 0 turn = K := by
  obtain ⟨R, hK⟩ := exists_isLongKnot K
  have hc : Continuous N.curve := N.contDiff_curve.continuous
  have h0 : N.curve 0 = 0 := by
    have h1 : Tendsto (fun s => N.curve (1 - s⁻¹)) atTop (𝓝 (N.curve (1 - 0))) :=
      (hc.tendsto _).comp (tendsto_const_nhds.sub tendsto_inv_atTop_zero)
    have h2 : Tendsto (fun s : ℝ => axis (-s⁻¹)) atTop (𝓝 (axis (-0))) :=
      ((contDiff_axis (n := 0)).continuous.tendsto _).comp tendsto_inv_atTop_zero.neg
    have h3 : (fun s => N.curve (1 - s⁻¹)) =ᶠ[atTop] fun s => axis (-s⁻¹) := by
      filter_upwards [eventually_ge_atTop (max R 4)] with s hs
      rw [← isTurn_turn.eq_right s ((le_max_right _ _).trans hs), h,
        hK.eq_axis s (((le_max_left _ _).trans hs).trans (le_abs_self s)), inversion_axis]
    have h4 := tendsto_nhds_unique (h1.congr' h3) h2
    rw [sub_zero, neg_zero, axis_zero] at h4
    rw [← h4]
    simpa using (N.periodic_curve 0).symm
  have hne : ∀ s, K s ≠ 0 := fun s hs => by
    have h1 : N.curve (turn s) = N.curve 0 := by rw [h, hs, h0]; simp [inversion]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := turn s)).1
      (N.coe_eq_of_curve_eq h1)
    have h2 := isTurn_turn.mem_Ioo s
    rw [← hn, zsmul_eq_mul, mul_one] at h2
    have a : (0 : ℤ) < n := by exact_mod_cast h2.1
    have b : n < 1 := by exact_mod_cast h2.2
    omega
  obtain ⟨N', W, hN', hl⟩ := exists_closure hK hne
  have key : N'.curve = N.curve := funext fun t => by
    have hp : ∀ M : Canon.Knot, M.curve t = M.curve (Int.fract t) := fun M => by
      have := M.periodic_curve.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at this
      exact this.symm
    rw [hp, hp N]
    rcases eq_or_lt_of_le (Int.fract_nonneg t) with e | e
    · have := hN'.eq_curve 0 (by simpa using hN'.pos.le)
      rw [add_zero] at this
      rw [← e, h0, ← this]
      exact axis_zero
    · obtain ⟨s, hs⟩ := mem_range_turn ⟨e, Int.fract_lt_one t⟩
      rw [← hs, h, ← hl, longFun, inversion_inversion, zero_add]
      rfl
  refine ⟨W, ⟨hN'.pos, hN'.le_half, fun s hs => ?_, fun x t hx ht => ?_⟩, hl ▸ ?_⟩
  · rw [← key]; exact hN'.eq_curve s hs
  · exact hN'.eq_offset x t hx (by rw [key]; exact ht)
  · funext s
    simp only [longFun, key]

/-- The closures of two long knots are isotopic exactly when the long knots are. -/
theorem isotopic_iff_isIsotopic {K K' : Knot.LongKnot} {N N' : Canon.Knot}
    (h : ∀ s, N.curve (turn s) = inversion (K s))
    (h' : ∀ s, N'.curve (turn s) = inversion (K' s)) :
    K.Isotopic K' ↔ N.type = N'.type := by
  obtain ⟨W, hW, hl⟩ := exists_isClear h
  obtain ⟨W', hW', hl'⟩ := exists_isClear h'
  obtain ⟨R, hK⟩ := exists_isLongKnot K
  obtain ⟨R', hK'⟩ := exists_isLongKnot K'
  obtain ⟨χ, V, hχ⟩ := exists_chart Canon.Knot.unknot 0
  obtain ⟨M, hM⟩ := exists_isTie hχ hK
  obtain ⟨M', hM'⟩ := exists_isTie hχ hK'
  have hU : Canon.Knot.unknot.1.IsUnknot := Link.isIsotopicUnoriented_refl _
  have e : M.1.IsIsotopic N.1 := isIsotopic_closure_of_isTie hU hM hW (by rw [hl]; exact .refl hK)
  have e' : M'.1.IsIsotopic N'.1 := isIsotopic_closure_of_isTie hU hM' hW'
    (by rw [hl']; exact .refl hK')
  rw [isotopic_iff, isLongIsotopic_iff_isIsotopic hU hU hM hM', Canon.Knot.type_eq_iff]
  exact ⟨fun i => (e.symm.trans i).trans e', fun i => (e.trans i).trans e'.symm⟩

/-- Every long knot is isotopic to one that misses the origin, and this one has a closure. -/
theorem exists_isotopic_curve (K : Knot.LongKnot) : ∃ (K₁ : Knot.LongKnot) (N : Canon.Knot),
    K.Isotopic K₁ ∧ ∀ s, N.curve (turn s) = inversion (K₁ s) := by
  obtain ⟨R, hK⟩ := exists_isLongKnot K
  obtain ⟨ℓ, e, h0⟩ := hK.exists_avoiding
  obtain ⟨R', -, hR'⟩ := e.exists_isLongKnot
  obtain ⟨N, W, -, hN⟩ := exists_closure hR' h0
  refine ⟨ofIsLongKnot hR', N, (isotopic_iff _ _).2 e, fun s => ?_⟩
  show _ = inversion (ℓ s)
  rw [← hN, longFun, inversion_inversion, zero_add]
  rfl

/-- Every knot is isotopic to the closure of a long knot. -/
theorem exists_type_eq (N : Canon.Knot) : ∃ (K : Knot.LongKnot) (M : Canon.Knot),
    N.type = M.type ∧ ∀ s, M.curve (turn s) = inversion (K s) := by
  obtain ⟨χ, W, hχ⟩ := exists_chart N 0
  obtain ⟨R, hR⟩ := exists_isLongKnot_longFun hχ isTurn_turn
  refine ⟨ofIsLongKnot hR, N.move χ.symm, Canon.Knot.type_eq_iff.2 (N.isIsotopic_move _),
    fun s => ?_⟩
  show _ = inversion (longFun N χ 0 turn s)
  rw [longFun, inversion_inversion, zero_add]
  rfl

/-- **Long knots are knots in the sphere.**  There is exactly one map from the isotopy classes of
long knots to those of knots which sends a long knot off the origin to its closure, the image
under the inversion with the origin added, and this map is a bijection. -/
theorem existsUnique_equiv_knotType : ∃! e : Quot Knot.LongKnot.Isotopic ≃ KnotType,
    ∀ (K : Knot.LongKnot) (N : Canon.Knot), (∀ s, N.curve (turn s) = inversion (K s)) →
      e (Quot.mk _ K) = N.type := by
  choose f N hf hN using exists_isotopic_curve
  have symm : ∀ {K K' : Knot.LongKnot}, K.Isotopic K' → K'.Isotopic K := fun h =>
    (isotopic_iff _ _).2 ((isotopic_iff _ _).1 h).symm
  have trans : ∀ {K K' K'' : Knot.LongKnot}, K.Isotopic K' → K'.Isotopic K'' → K.Isotopic K'' :=
    fun h h' => (isotopic_iff _ _).2 (((isotopic_iff _ _).1 h).trans ((isotopic_iff _ _).1 h'))
  have hiff : ∀ K K', K.Isotopic K' ↔ (N K).type = (N K').type := fun K K' =>
    ⟨fun h => (isotopic_iff_isIsotopic (hN K) (hN K')).1 (trans (symm (hf K)) (trans h (hf K'))),
      fun h => trans (hf K) (trans ((isotopic_iff_isIsotopic (hN K) (hN K')).2 h) (symm (hf K')))⟩
  have hspec : ∀ (K : Knot.LongKnot) (M : Canon.Knot),
      (∀ s, M.curve (turn s) = inversion (K s)) → (N K).type = M.type := fun K M h =>
    (isotopic_iff_isIsotopic (hN K) h).1 (symm (hf K))
  let F : Quot Knot.LongKnot.Isotopic → KnotType :=
    Quot.lift (fun K => (N K).type) fun K K' => (hiff K K').1
  have hF : Bijective F := by
    refine ⟨fun a b => ?_, fun c => ?_⟩
    · induction a using Quot.ind with | _ K
      induction b using Quot.ind with | _ K'
      exact fun h => Quot.sound ((hiff K K').2 h)
    · induction c using Quotient.ind with | _ M₀
      obtain ⟨K, M, hM, h⟩ := exists_type_eq M₀
      exact ⟨Quot.mk _ K, (hspec K M h).trans hM.symm⟩
  refine ⟨Equiv.ofBijective F hF, hspec, fun e he => Equiv.ext fun a => ?_⟩
  induction a using Quot.ind with | _ K
  rw [Quot.sound (hf K), he _ _ (hN K)]
  exact ((hspec _ _ (hN K))).symm

end Checks.LongKnots
