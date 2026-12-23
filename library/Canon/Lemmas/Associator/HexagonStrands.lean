/-
The hexagon equations at any three of `n` strands.
-/
import Canon.Associator.Hexagon
import Canon.Lemmas.Associator.PentagonHexagon.Basic

/-!
# The hexagon equations at any three strands

Furusho writes the two hexagon equations, like the pentagon equation, with the generators `t_ij` of
the completed Lie algebra on four strands.  The algebra on three strands is a retract of the one on
`n` strands, so the equations hold in the one exactly when they hold in the other.

## Main results

* `Associator.satisfiesHexagons_iff_strands`: the equations at any three of `n` strands.
-/

open PowerSeries ChordDiagram HorizontalAlgebra

namespace Associator

variable {k : Type*} [CommRing k]

/-- The inclusion of a retract keeps inverses of series, where they exist. -/
private theorem map_inverse {S T : Type*} [Ring S] [Ring T] [Algebra k S] [Algebra k T]
    (f : S →ₐ[k] T) (g : T →ₐ[k] S) (h : g.comp f = AlgHom.id k S) (x : S⟦X⟧) :
    PowerSeries.map f.toRingHom (Ring.inverse x) =
      Ring.inverse (PowerSeries.map f.toRingHom x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map (PowerSeries.map f.toRingHom).toMonoidHom u)).symm
  · rw [Ring.inverse_non_unit _ hx, map_zero, Ring.inverse_non_unit]
    intro hu
    have hgx : PowerSeries.map g.toRingHom (PowerSeries.map f.toRingHom x) = x := by
      ext d
      exact DFunLike.congr_fun h (coeff d x)
    exact hx (hgx ▸ hu.map (PowerSeries.map g.toRingHom))

variable [Algebra ℚ k]

/-- **The hexagon equations at any three strands.**  A pair satisfies the two hexagon equations on
three strands exactly when it satisfies them in the completed algebra of infinitesimal braids on any
number of strands, at any three of these: for the first three of four strands, as Furusho writes
them. -/
theorem satisfiesHexagons_iff_strands {n : ℕ} {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (μ : k) (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    SatisfiesHexagons μ φ ↔
      expSeries ((2⁻¹ : ℚ) • μ) (chord k i l hil + chord k j l hjl) =
        eval φ (chord k i l hil) (chord k i j hij) *
          expSeries ((2⁻¹ : ℚ) • μ) (chord k i l hil) *
          Ring.inverse (eval φ (chord k i l hil) (chord k j l hjl)) *
          expSeries ((2⁻¹ : ℚ) • μ) (chord k j l hjl) *
          eval φ (chord k i j hij) (chord k j l hjl) ∧
      expSeries ((2⁻¹ : ℚ) • μ) (chord k i j hij + chord k i l hil) =
        Ring.inverse (eval φ (chord k j l hjl) (chord k i l hil)) *
          expSeries ((2⁻¹ : ℚ) • μ) (chord k i l hil) *
          eval φ (chord k i j hij) (chord k i l hil) *
          expSeries ((2⁻¹ : ℚ) • μ) (chord k i j hij) *
          Ring.inverse (eval φ (chord k i j hij) (chord k j l hjl)) := by
  have hp : Function.Injective ![i, j, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›
  let p := ![i, j, l]
  let f : HorizontalAlgebra k 3 →ₐ[k] HorizontalAlgebra k n :=
    liftFamily (fun a b => if h : p a = p b then 0 else chord k (p a) (p b) h)
      (fun a b => by
        by_cases h : p a = p b
        · rw [dif_pos h, dif_pos h.symm]
        · rw [dif_neg h, dif_neg (Ne.symm h), chord_comm])
      (fun a b c hab hac hbc => by
        rw [dif_neg (hp.ne hab), dif_neg (hp.ne hac), dif_neg (hp.ne hbc)]
        exact chord_mul_add _ _ _ _ _ _)
      fun a b c d => by omega
  have hf (a b : Fin 3) (h : a ≠ b) : f (chord k a b h) = chord k (p a) (p b) (hp.ne h) :=
    (liftFamily_chord _ _ _ _ a b h).trans (dif_neg (hp.ne h))
  have hgf : (restrict k p hp).comp f = AlgHom.id k _ := algHom_ext fun c => by
    obtain ⟨a, b, h, rfl⟩ := Chord.exists_eq_mk c
    exact (congrArg _ (hf a b h)).trans (restrict_chord p hp a b _)
  have hinj : Function.Injective (PowerSeries.map f.toRingHom) :=
    Function.LeftInverse.injective (g := PowerSeries.map (restrict k p hp).toRingHom) fun x => by
      ext d
      exact DFunLike.congr_fun hgf (coeff d x)
  rw [SatisfiesHexagons, ← hinj.eq_iff, ← hinj.eq_iff]
  simp only [map_mul, map_inverse f _ hgf, map_expSeries, map_eval_pair, map_add, hf]
  rfl

end Associator
