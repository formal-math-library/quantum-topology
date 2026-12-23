/-
The upper open side as the open solid torus without an arc.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Sides
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle

/-!
# The upper open side as an open solid torus without an arc

In the coordinates `u = e^{iy}` and `ζ` with `A = y/p`, `e^{iB} = (ζ/|ζ|) e^{iqy/p}` the lens
space off the core `z = 0` is `ℂ × Circle`, and the upper open side becomes the disc `|ζ| < 1`
times the circle without the arc over `u = 1` with polar equation `|ζ| = arcRadius (β / riseB)`,
`0 < β < riseB`.

## Main definitions

* `FarFloer.LensBerge.Projection.solidCoords`: the coordinates, as a map of `ℂ × Circle` into the
  lens space.
* `FarFloer.LensBerge.arcRadius`: the polar equation of the arc.
* `FarFloer.LensBerge.Datum.arcComplement`: the solid torus without the arc.

## Main results

* `FarFloer.LensBerge.Projection.isOpenEmbedding_solidCoords`: the coordinates are an open
  embedding.
* `FarFloer.LensBerge.Datum.exists_homeomorph_upperSide`: the upper open side is the solid torus
  without the arc.
-/

open Set Metric Real Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge

variable {p : ℕ} {q : ℤ} {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L}

/-! ### The coordinates -/

namespace Projection

variable (π' : Projection p q oL)

/-- The coordinates before the angle is wrapped. -/
def solidLift (c : ℂ × ℝ) : L :=
  π' (sidePoint (c.2 / p, Complex.exp (((q * c.2 / p : ℝ) : ℂ) * Complex.I) * c.1))

/-- The coordinates off the core `z = 0`. -/
def solidCoords (c : ℂ × Circle) : L := π'.solidLift (c.1, Complex.arg c.2)

/-- Two pairs have the same coordinates exactly when the angles differ by whole turns. -/
theorem solidLift_eq_iff (hp : 0 < p) {c c' : ℂ × ℝ} :
    π'.solidLift c = π'.solidLift c' ↔ c'.1 = c.1 ∧ ∃ M : ℤ, c'.2 = c.2 + 2 * π * M := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hE : ∀ (M : ℤ), Complex.exp (((q * (c.2 + 2 * π * M) / p : ℝ) : ℂ) * Complex.I) =
      deck p q M * Complex.exp (((q * c.2 / p : ℝ) : ℂ) * Complex.I) := fun M => by
    rw [deck, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine (π'.isQuotientProjection.side_eq_iff hp).trans ⟨?_, ?_⟩
  · rintro ⟨M, hA, hζ⟩
    have hy : c'.2 = c.2 + 2 * π * M := by
      field_simp at hA
      linarith
    refine ⟨?_, M, hy⟩
    dsimp only at hζ
    rw [hy, hE, mul_assoc] at hζ
    exact mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (by rw [mul_assoc, mul_assoc]; exact hζ)
  · rintro ⟨h1, M, hy⟩
    refine ⟨M, ?_, ?_⟩
    · dsimp only
      rw [hy]
      ring
    · dsimp only
      rw [hy, h1, hE, mul_assoc]

/-- The coordinates agree with their lift. -/
theorem solidCoords_exp (hp : 0 < p) (ζ : ℂ) (y : ℝ) :
    π'.solidCoords (ζ, Circle.exp y) = π'.solidLift (ζ, y) := by
  refine (π'.solidLift_eq_iff hp).2 ⟨rfl, ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp y)).symm
  refine ⟨m, ?_⟩
  dsimp only
  linarith

/-- The lift is continuous. -/
theorem continuous_solidLift : Continuous π'.solidLift :=
  π'.continuous.comp (continuous_sidePoint.comp (by fun_prop))

/-- The lift is open. -/
theorem isOpenMap_solidLift (hp : 0 < p) : IsOpenMap π'.solidLift := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  let e : ℂ × ℝ ≃ₜ ℝ × ℂ :=
    { toFun := fun c => (c.2 / p, Complex.exp (((q * c.2 / p : ℝ) : ℂ) * Complex.I) * c.1)
      invFun := fun c =>
        (Complex.exp (((-(q * c.1) : ℝ) : ℂ) * Complex.I) * c.2, (p : ℝ) * c.1)
      left_inv := fun c => by
        refine Prod.ext ?_ (mul_div_cancel₀ _ hp')
        dsimp only
        rw [← mul_assoc, ← Complex.exp_add]
        convert one_mul c.1
        rw [← Complex.exp_zero]
        congr 1
        push_cast
        ring
      right_inv := fun c => by
        refine Prod.ext (mul_div_cancel_left₀ _ hp') ?_
        dsimp only
        rw [← mul_assoc, ← Complex.exp_add]
        convert one_mul c.2
        rw [← Complex.exp_zero]
        congr 1
        have hc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        push_cast
        field_simp
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact π'.isOpenMap.comp (isOpenMap_sidePoint.comp e.isOpenMap)

/-- The coordinates are an open embedding. -/
theorem isOpenEmbedding_solidCoords (hp : 0 < p) : IsOpenEmbedding π'.solidCoords := by
  have hq : IsOpenQuotientMap (Prod.map id Circle.exp : ℂ × ℝ → ℂ × Circle) :=
    IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  have he : π'.solidCoords ∘ Prod.map id Circle.exp = π'.solidLift :=
    funext fun c => π'.solidCoords_exp hp c.1 c.2
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact hq.isQuotientMap.continuous_iff.2 (he ▸ π'.continuous_solidLift)
  · rintro ⟨ζ, u⟩ ⟨ζ', u'⟩ h
    obtain ⟨h1, M, h2⟩ := (π'.solidLift_eq_iff hp).1 h
    refine Prod.ext h1.symm ?_
    change u = u'
    dsimp only at h2
    rw [← Circle.exp_arg u, ← Circle.exp_arg u', h2]
    exact Circle.exp_eq_exp.2 ⟨-M, by push_cast; ring⟩
  · intro U hU
    have : π'.solidCoords '' U = π'.solidLift '' (Prod.map id Circle.exp ⁻¹' U) := by
      rw [← he, image_comp, image_preimage_eq _ hq.surjective]
    rw [this]
    exact π'.isOpenMap_solidLift hp _ (hU.preimage hq.continuous)

/-- The height in these coordinates. -/
theorem height_solidCoords (c : ℂ × Circle) :
    π'.height (π'.solidCoords c) = (1 - ‖c.1‖ ^ 2) / (1 + ‖c.1‖ ^ 2) := by
  rw [solidCoords, solidLift, π'.height_apply, hgt_sidePoint]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The height is positive exactly on the open disc. -/
theorem height_solidCoords_pos_iff (c : ℂ × Circle) :
    0 < π'.height (π'.solidCoords c) ↔ ‖c.1‖ < 1 := by
  rw [π'.height_solidCoords, div_pos_iff_of_pos_right (by positivity), sub_pos,
    sq_lt_one_iff_abs_lt_one, abs_norm]

/-- A point of positive height has coordinates. -/
theorem exists_solidCoords_eq (hp : 0 < p) {x : L} (hx : 0 < π'.height x) :
    ∃ c, π'.solidCoords c = x := by
  obtain ⟨y, rfl⟩ := π'.surjective x
  rw [π'.height_apply] at hx
  have hz : zc y ≠ 0 := fun h => by
    simp only [hgt, h, map_zero, zero_sub, Left.neg_pos_iff] at hx
    exact (Complex.normSq_nonneg _).not_gt hx
  obtain ⟨A, ζ, rfl⟩ : ∃ A ζ, sidePoint (A, ζ) = y := ⟨_, _, exists_sidePoint y hz⟩
  refine ⟨(Complex.exp (((-(q * A) : ℝ) : ℂ) * Complex.I) * ζ, Circle.exp (p * A)), ?_⟩
  rw [π'.solidCoords_exp hp, solidLift]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  dsimp only
  rw [mul_div_cancel_left₀ _ hp', ← mul_assoc, ← Complex.exp_add]
  congr 3
  convert one_mul ζ
  rw [← Complex.exp_zero]
  congr 1
  have hc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  ring

end Projection

/-! ### The arc -/

/-- The inverse of the rise on its first half period, extended constantly. -/
def turnInv : ℝ → ℝ := fun s => Function.invFunOn turn (Icc 0 π) (max 0 (min 1 s))

/-- Every value between `0` and `1` is taken. -/
theorem turnInv_spec (s : ℝ) :
    turnInv s ∈ Icc 0 π ∧ turn (turnInv s) = max 0 (min 1 s) := by
  have h : ∃ θ ∈ Icc 0 π, turn θ = max 0 (min 1 s) :=
    intermediate_value_Icc pi_pos.le contDiff_turn.continuous.continuousOn
      (by rw [turn_zero, turn_eq_one le_rfl (by linarith [pi_pos])]
          exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

/-- The inverse undoes the rise. -/
theorem turnInv_turn {θ : ℝ} (h : θ ∈ Icc 0 π) : turnInv (turn θ) = θ := by
  have h01 : turn θ ∈ Icc (0 : ℝ) 1 := by
    rw [turn_eq_smoothTransition (by linarith [h.1, pi_pos]) (by linarith [h.2, pi_pos])]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  refine strictMonoOn_turn.injOn (turnInv_spec _).1 h ?_
  rw [(turnInv_spec _).2, min_eq_right h01.2, max_eq_right h01.1]

/-- The inverse is continuous. -/
theorem continuous_turnInv : Continuous turnInv := by
  -- its graph is closed and it takes values in a compact interval
  have hgraph : IsClosed {x : ℝ × ℝ | x.2 ∈ Icc 0 π ∧ turn x.2 = max 0 (min 1 x.1)} :=
    (isClosed_Icc.preimage continuous_snd).inter (isClosed_eq
      (contDiff_turn.continuous.comp continuous_snd) (by fun_prop))
  let g : ℝ → Icc (0 : ℝ) π := fun s => ⟨turnInv s, (turnInv_spec s).1⟩
  refine continuous_subtype_val.comp (show Continuous g from ?_)
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have he : g ⁻¹' C = Prod.fst '' {x : ℝ × Icc (0 : ℝ) π |
      ((x.1, (x.2 : ℝ)) ∈ {x : ℝ × ℝ | x.2 ∈ Icc 0 π ∧ turn x.2 = max 0 (min 1 x.1)}) ∧
        x.2 ∈ C} := by
    ext s
    constructor
    · exact fun hs => ⟨(s, g s), ⟨turnInv_spec s, hs⟩, rfl⟩
    · rintro ⟨⟨s', θ⟩, ⟨⟨hθ, he⟩, hC'⟩, rfl⟩
      have : g s' = θ := Subtype.ext (strictMonoOn_turn.injOn (turnInv_spec s').1 hθ
        ((turnInv_spec s').2.trans he.symm))
      rw [mem_preimage, this]
      exact hC'
  rw [he]
  exact isClosedMap_fst_of_compactSpace _
    ((hgraph.preimage (by fun_prop)).inter (hC.preimage continuous_snd))

/-- The polar equation of the arc: the ratio of the radii at the height `sin θ / 2` where the
rise has reached `s`. -/
def arcRadius (s : ℝ) : ℝ := Datum.radius (sin (turnInv s) / 2)

/-- The polar equation is continuous. -/
theorem continuous_arcRadius : Continuous arcRadius := by
  have hW : Continuous fun θ : ℝ => radiusW (sin θ / 2) := by unfold radiusW; fun_prop
  have hZ : Continuous fun θ : ℝ => radiusZ (sin θ / 2) := by unfold radiusZ; fun_prop
  refine Continuous.div (hW.comp continuous_turnInv) ?_ fun s => ?_
  · exact hZ.comp continuous_turnInv
  · exact (Real.sqrt_pos.2 (by linarith [neg_one_le_sin (turnInv s)])).ne'

/-- At its ends the arc reaches the unit circle. -/
theorem arcRadius_zero : arcRadius 0 = 1 ∧ arcRadius 1 = 1 := by
  have h0 : turnInv 0 = 0 := by
    have := turnInv_turn (θ := 0) ⟨le_rfl, pi_pos.le⟩
    rwa [turn_zero] at this
  have h1 : turnInv 1 = π := by
    have := turnInv_turn (θ := π) ⟨pi_pos.le, le_rfl⟩
    rwa [turn_eq_one le_rfl (by linarith [pi_pos])] at this
  simp [arcRadius, h0, h1, Datum.radius, radiusW, radiusZ]

/-- Between its ends the arc stays inside the unit circle. -/
theorem arcRadius_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : arcRadius s ∈ Ioo 0 1 := by
  obtain ⟨⟨h0, h1⟩, ht⟩ := turnInv_spec s
  rw [min_eq_right hs.2.le, max_eq_right hs.1.le] at ht
  have hsin : 0 < sin (turnInv s) := by
    refine sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 ?_) (lt_of_le_of_ne h1 ?_)
    · intro h
      rw [← h, turn_zero] at ht
      exact hs.1.ne ht
    · intro h
      rw [h, turn_eq_one le_rfl (by linarith [pi_pos])] at ht
      exact hs.2.ne' ht
  have h2 := sin_le_one (turnInv s)
  have hz : 0 < radiusZ (sin (turnInv s) / 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨div_pos (Real.sqrt_pos.2 (by linarith)) hz, (div_lt_one hz).2 ?_⟩
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-! ### The homeomorphism -/

namespace Datum

variable (d : Datum)

/-- The open solid torus without the arc. -/
def arcComplement : Set (ℂ × Circle) :=
  {c | ‖c.1‖ < 1 ∧ ¬ (c.2 = 1 ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
    c.1 = (arcRadius s : ℂ) * Complex.exp ((d.riseB * s : ℝ) * Complex.I))}

variable (π' : Projection d.p d.q oL)

/-- Inside the disc a pair lies over the knot exactly on the arc over `u = 1`. -/
theorem solidCoords_mem_knotSet_iff {c : ℂ × Circle} (hc : ‖c.1‖ < 1) :
    π'.solidCoords c ∈ d.knotSet π'.toFun ↔ c.2 = 1 ∧ ∃ s ∈ Ioo (0 : ℝ) 1,
      c.1 = (arcRadius s : ℂ) * Complex.exp ((d.riseB * s : ℝ) * Complex.I) := by
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
  constructor
  · intro hk
    set A := Complex.arg c.2 / d.p
    set ζ' := Complex.exp (((d.q * Complex.arg c.2 / d.p : ℝ) : ℂ) * Complex.I) * c.1
    have hn : ‖ζ'‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hc.le
    obtain ⟨M, hA, θ, hθ, hζ⟩ :=
      d.eq_lattice_of_mem_knotSet π'.isQuotientProjection (c := (A, ζ')) hk hn
    have hy : Complex.arg c.2 = 2 * π * M := by
      simp only [A] at hA
      field_simp at hA
      linarith
    have hu : c.2 = 1 := by
      rw [← Circle.exp_arg c.2, hy, Circle.exp_eq_one]
      exact ⟨M, by ring⟩
    have h1 : c.1 = (Datum.radius (sin θ / 2) : ℂ) *
        Complex.exp ((d.riseB * turn θ : ℝ) * Complex.I) := by
      refine mul_left_cancel₀ (Complex.exp_ne_zero
        (((d.q * Complex.arg c.2 / d.p : ℝ) : ℂ) * Complex.I)) (hζ.trans ?_)
      congr 1
      rw [deck, hy]
      congr 1
      push_cast
      ring
    refine ⟨hu, turn θ, ?_, ?_⟩
    · have h01 : turn θ ∈ Icc (0 : ℝ) 1 := by
        rw [turn_eq_smoothTransition (by linarith [hθ.1, pi_pos]) (by linarith [hθ.2, pi_pos])]
        exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
      have hlt : arcRadius (turn θ) < 1 := by
        rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Datum.radius_nonneg _)] at hc
        rwa [arcRadius, turnInv_turn hθ]
      refine ⟨lt_of_le_of_ne h01.1 fun h => ?_, lt_of_le_of_ne h01.2 fun h => ?_⟩
      · rw [← h, arcRadius_zero.1] at hlt
        exact hlt.false
      · rw [h, arcRadius_zero.2] at hlt
        exact hlt.false
    · rw [arcRadius, turnInv_turn hθ]
      exact h1
  · rintro ⟨hu, s, hs, h1⟩
    obtain ⟨hθ, ht⟩ := turnInv_spec s
    rw [min_eq_right hs.2.le, max_eq_right hs.1.le] at ht
    refine ⟨turnInv s, ?_⟩
    have hv : height (turnInv s) 0 ∈ Ioc (-1) 1 := by
      simp [height]
      constructor <;> linarith [neg_one_le_sin (turnInv s), sin_le_one (turnInv s)]
    dsimp only
    rw [point_eq_sidePoint hv, d.angleA_core hθ.1 hθ.2, d.angleB_core, ht]
    have hc' : c = ((arcRadius s : ℂ) * Complex.exp ((d.riseB * s : ℝ) * Complex.I),
        Circle.exp 0) := Prod.ext h1 (by rw [hu, Circle.exp_zero])
    rw [hc', π'.solidCoords_exp d.p_pos, Projection.solidLift]
    simp [arcRadius, height, div_eq_mul_inv]

/-- The coordinates carry the solid torus without the arc onto the upper open side. -/
theorem image_arcComplement : π'.solidCoords '' d.arcComplement = d.upperSide π' := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, ⟨hc, hk⟩, rfl⟩
    exact ⟨(π'.height_solidCoords_pos_iff c).2 hc,
      fun h => hk ((d.solidCoords_mem_knotSet_iff π' hc).1 h)⟩
  · rintro x ⟨hx, hk⟩
    obtain ⟨c, rfl⟩ := π'.exists_solidCoords_eq d.p_pos hx
    have hc := (π'.height_solidCoords_pos_iff c).1 hx
    exact ⟨c, ⟨hc, fun h => hk ((d.solidCoords_mem_knotSet_iff π' hc).2 h)⟩, rfl⟩

/-- **The upper open side is the open solid torus without the arc.** -/
theorem exists_homeomorph_upperSide :
    ∃ e : d.arcComplement ≃ₜ d.upperSide π', ∀ c, (e c : L) = π'.solidCoords c :=
  ⟨((π'.isOpenEmbedding_solidCoords d.p_pos).isEmbedding.homeomorphImage d.arcComplement).trans
    (Homeomorph.setCongr (d.image_arcComplement π')), fun _ => rfl⟩

end Datum

end FarFloer.LensBerge

end
