/-
Pulled tight curves have embedded lifts.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.Cusp
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve

/-!
# Pulled tight curves have embedded lifts

Every primitive class has a position as a straight line, a geodesic or a deep horocycle, with the
fewest self-intersections, finitely many.  A pulled tight curve that is no proper power has as few,
so its lifts to the disc are embedded.

## Main results

* `BorderedFloer.CurvePosition.exists_isTightLine`: straight positions of primitive classes.
* `BorderedFloer.CurvePosition.isPrimitive_of_not_isProperPower`: curves that are no proper powers.
* `BorderedFloer.CurvePosition.injective_lift_of_isPulledTight`: embedded lifts.
* `BorderedFloer.CurvePosition.finite_selfIntersections_of_isPulledTight`: finitely many double
  points.
-/

open Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurvePosition

open PuncturedTorus

/-- Every primitive class has a straight tight position, smooth in the torus. -/
theorem exists_isTightLine {W : FreeGroup (Fin 2)} (hW : IsPrimitive W) :
    ∃ (W₀ : FreeGroup (Fin 2)) (L : ℝ → ℝ × ℝ), ConjClasses.mk W = ConjClasses.mk W₀ ∧
      IsTightLine W₀ L ∧ IsImmersedCurve (fun t => proj (L t)) ∧
        holonomy (fun t => proj (L t)) = ConjClasses.mk W₀ := by
  rcases isPeripheral_or_nonempty_axis hW with h | ⟨⟨A⟩⟩
  · obtain ⟨W₀, e, ⟨P⟩⟩ := exists_cusp_of_isPeripheral h
    exact ⟨W₀, P.strip.line fun _ => -2, e,
      P.isTightLine continuous_const (fun _ => rfl) fun _ => by norm_num,
      P.strip.isImmersedCurve_proj_line contDiff_const fun _ => rfl⟩
  · obtain ⟨ε, hε, hA⟩ := A.exists_isTightLine hW
    exact ⟨W, A.strip.line fun _ => 0, rfl, hA _ (isSmall_zero hε.le),
      A.strip.isImmersedCurve_proj_line contDiff_const fun _ => rfl⟩

/-- A curve whose class is no proper power has primitive holonomy. -/
theorem isPrimitive_of_not_isProperPower {c : DecoratedCurve} (hc : ¬ c.IsProperPower)
    {W : FreeGroup (Fin 2)} (hW : holonomy c.curve = ConjClasses.mk W) : IsPrimitive W :=
  fun g n hn e => hc ((isProperPower_iff c).2 ⟨g, n, hn, by rw [hW, e]⟩)

/-- The holonomy of a curve is that of any of its lifts to the disc. -/
theorem holonomy_eq_of_lift {γ L : ℝ → ℝ × ℝ} (hγ : IsClosedCurve γ) {W : FreeGroup (Fin 2)}
    (hL : IsEquivariantCurve W L) {q : ℤ × ℤ} (hp : ∀ t, proj (L t) = γ t + latticePoint q) :
    holonomy γ = ConjClasses.mk W := by
  rw [← (exists_isSheet_proj_comp hL).2, funext hp]
  exact holonomy_eq_of_isFreelyHomotopic (isFreelyHomotopic_add hγ q)

/-- Every lift of a pulled tight curve that is no proper power is embedded. -/
theorem injective_lift_of_isPulledTight {c : DecoratedCurve} (hc : ¬ c.IsProperPower)
    (ht : c.IsPulledTight) {W : FreeGroup (Fin 2)} {L : ℝ → ℝ × ℝ} (hL : IsEquivariantCurve W L)
    {q : ℤ × ℤ} (hp : ∀ t, proj (L t) = c.curve t + latticePoint q) : Function.Injective L := by
  have hW := holonomy_eq_of_lift c.isImmersed.1 hL hp
  obtain ⟨W₀, L₀, e, hT, himm, hhol⟩ := exists_isTightLine (isPrimitive_of_not_isProperPower hc hW)
  have hle := ht.2 _ himm ((isFreelyHomotopic_iff_holonomy_eq c.isImmersed.1 himm.1).2
    (by rw [hW, hhol, e]))
  obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
  have hL' := hL.translate k
  rw [hk] at hL'
  have hp' : ∀ t, proj (act k (L t)) = c.curve t + latticePoint (q + ab k) := fun t => by
    rw [proj_act _ (hL.2.1 t), hp, latticePoint_add, add_assoc]
  have hinj := hT.injective_of_le (fun h1 => (isPrimitive_of_not_isProperPower hc hW).ne_one
    (conj_eq_one_iff.1 (hk.trans h1)))
    hT.finite_selfIntersections hL' hp' hle
  intro s t h
  exact hinj (show act k (L s) = act k (L t) by rw [h])

/-- A pulled tight curve that is no proper power meets itself finitely often. -/
theorem finite_selfIntersections_of_isPulledTight {c : DecoratedCurve} (hc : ¬ c.IsProperPower)
    (ht : c.IsPulledTight) : (selfIntersections c.curve).Finite := by
  obtain ⟨W, hW⟩ := ConjClasses.exists_rep (holonomy c.curve)
  obtain ⟨W₀, L₀, e, hT, himm, hhol⟩ :=
    exists_isTightLine (isPrimitive_of_not_isProperPower hc hW.symm)
  exact finite_of_encard_le_coe ((ht.2 _ himm ((isFreelyHomotopic_iff_holonomy_eq c.isImmersed.1
    himm.1).2 (by rw [hhol, ← e]; exact hW.symm))).trans
      hT.finite_selfIntersections.cast_ncard_eq.symm.le)

end BorderedFloer.CurvePosition
