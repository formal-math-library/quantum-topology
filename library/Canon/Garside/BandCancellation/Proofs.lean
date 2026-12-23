import Canon.Garside.BandCancellation.Statements
import Canon.Lemmas.Garside.BandCancel

/-!
# Proof of the left cancellation theorem for band generators

The theorem is an instance of the cancellation theorem for complemented presentations
(`Complemented.main`), applied to the band complement `Braid.Chord.compl`; the ten cases are the
ten values of that complement on two chords (`Canon.Lemmas.Garside.BandCancel`).
-/

namespace Braid

set_option linter.unusedVariables false in
/-- Left cancellation for band generators in the monoid of positive band words, in all ten
cases.

Route: Birman, Ko and Lee prove their Theorem 2.4 by Garside's double induction, on the word
length and on the number of elementary transformations, case by case. Here that induction is
carried out once, for an arbitrary complemented presentation (`Complemented.main`, with
`Complemented.presented_main` for the presented monoid); its hypothesis is the cube condition
on triples of generators, as in Dehornoy's word reversing. Departures: the relation
`a t s * a t r * a s q = a r q * a r s * a t q` for two crossing chords is first derived from the
defining relations (`Braid.BandMonoid.word_compl_eq`), so that every pair of generators has a
complement, and the case analysis of the published proof over triples of generators is replaced
by a reduction along order embeddings to the chords on six points, where the cube condition is
evaluated (`Braid.Chord.checkBelow_six`, `Braid.Chord.cube_compl`). The ten cases are then read
off in `Braid.BandMonoid.cancel_same`, `cancel_hi`, `cancel_mid`, `cancel_lo`, `cancel_sep`,
`cancel_cross` and their mirror forms. The hypothesis `2 ≤ n` of the statement is not used. -/
theorem BandMonoid.left_cancellation_proved (n : ℕ) (hn : 2 ≤ n) (t s r q : Fin n) (hst : s < t)
    (hqr : q < r) (X Y : BandMonoid n)
    (h : BandMonoid.a t s * X = BandMonoid.a r q * Y) :
    (t = r → s = q → X = Y) ∧
      (t = r → q < s → ∃ Z : BandMonoid n,
        X = BandMonoid.a s q * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (t = r → s < q → ∃ Z : BandMonoid n,
        X = BandMonoid.a t q * Z ∧ Y = BandMonoid.a q s * Z) ∧
      (t = q → ∃ Z : BandMonoid n,
        X = BandMonoid.a r s * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (s = r → ∃ Z : BandMonoid n,
        X = BandMonoid.a s q * Z ∧ Y = BandMonoid.a t q * Z) ∧
      (s = q → r < t → ∃ Z : BandMonoid n,
        X = BandMonoid.a t r * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (s = q → t < r → ∃ Z : BandMonoid n,
        X = BandMonoid.a r s * Z ∧ Y = BandMonoid.a r t * Z) ∧
      (t ≠ r → t ≠ q → s ≠ r → s ≠ q →
        0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
          ∃ Z : BandMonoid n, X = BandMonoid.a r q * Z ∧ Y = BandMonoid.a t s * Z) ∧
      (q < s → s < r → r < t → ∃ Z : BandMonoid n,
        X = BandMonoid.a t r * BandMonoid.a s q * Z ∧
          Y = BandMonoid.a t q * BandMonoid.a r s * Z) ∧
      (s < q → q < t → t < r → ∃ Z : BandMonoid n,
        X = BandMonoid.a t q * BandMonoid.a r s * Z ∧
          Y = BandMonoid.a r t * BandMonoid.a q s * Z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl rfl
    exact BandMonoid.cancel_same h
  · rintro rfl hqs
    exact BandMonoid.cancel_hi hqs hst h
  · rintro rfl hsq
    exact BandMonoid.cancel_hi' hsq hqr h
  · rintro rfl
    exact BandMonoid.cancel_mid hst hqr h
  · rintro rfl
    exact BandMonoid.cancel_mid' hqr hst h
  · rintro rfl hrt
    exact BandMonoid.cancel_lo hqr hrt h
  · rintro rfl htr
    exact BandMonoid.cancel_lo' hst htr h
  · intro _ _ _ _ hpos
    exact BandMonoid.cancel_sep hst hqr hpos h
  · intro hqs hsr hrt
    exact BandMonoid.cancel_cross hqs hsr hrt h
  · intro hsq hqt htr
    exact BandMonoid.cancel_cross' hsq hqt htr h

end Braid
