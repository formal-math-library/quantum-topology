/-
The Whitehead double by a framed tube and the untwisted pattern.
-/
import Canon.Knot.WhiteheadDouble
import Canon.Lemmas.Kirby.TubeTrace

/-!
# Whitehead doubles by framed tubes

`Knot.IsWhiteheadDouble` carries the `t`-twisted pattern into the 3-sphere by a zero-framed tube.
One can also leave the pattern untwisted and let the tube have the framing `t`: its longitude is
then a parallel of the companion whose linking number with the companion is `t`.

## Main result

* `Knot.isWhiteheadDouble_iff_sphereLinkingNumber`: the two descriptions give the same knots.
-/

open scoped Manifold
open Metric

namespace Knot

variable {K D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {b : Bool}

/-- **The twist of a Whitehead double is the framing of its tube.**  The `t`-twisted Whitehead
doubles of a knot `K` of the 3-sphere are the images of the untwisted Whitehead pattern under the
orientation-preserving tubes around `K` that take the longitude of the solid torus to a parallel
of `K` with linking number `t`, up to isotopy. -/
theorem isWhiteheadDouble_iff_sphereLinkingNumber :
    IsWhiteheadDouble (Manifold.sphereOrientation 3) K t b D ↔
      ∃ T : Tube K, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        (T.corePair 0).sphereLinkingNumber 0 1 = t ∧
        ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
          (∀ s, D' 0 s = T 0 (whiteheadClasp b s)) ∧ D.IsotopicB D' := by
  constructor
  · rintro ⟨T, hz, ho, D', hD', hD⟩
    exact ⟨T.twist fun _ => t, fun i => (Tube.twist_preserves_iff _).2 (ho i),
      Tube.sphereLinkingNumber_corePair_twist_of_isZeroFramed hz ho _ 0, D', hD', hD⟩
  · rintro ⟨T, ho, ht, D', hD', hD⟩
    have h0 : T.HasFraming 0 t :=
      (T.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
        ((Tube.preservesOrientation_sphere_iff _).1 ho 0 (0, 0)) (T.parallelLoop 0)
        (T.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) t).2 ht
    have h1 : (T.twist fun _ => -t).HasFraming 0 (t + -t) :=
      (T.hasFraming_twist_iff (fun _ => -t) 0 t).2 h0
    rw [add_neg_cancel] at h1
    refine ⟨T.twist fun _ => -t, fun i => ?_, fun i => (Tube.twist_preserves_iff _).2 (ho i), D',
      fun s => ?_, hD⟩
    · rw [Subsingleton.elim i 0]
      exact h1.trans (zpow_zero _)
    · have h2 := T.twist_neg_twist_apply (fun _ => -t) 0 (whiteheadClasp b s)
      simp only [neg_neg] at h2
      exact (hD' s).trans h2.symm

end Knot
