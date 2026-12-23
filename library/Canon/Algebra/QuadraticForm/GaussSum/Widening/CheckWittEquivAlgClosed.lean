import Canon.Algebra.QuadraticForm.GaussSum.Widening.WittEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

universe u v

namespace GaussSumWitt

/-- For metric groups `G`, `H` with values in `kˣ`, `k` algebraically closed of characteristic
`0`: `WittEquiv G H` holds iff some, equivalently every, pair `A`, `B` with
`A.IsAnisotropicSubquotientOf G` and `B.IsAnisotropicSubquotientOf H` is isometric (the source's
Lemma A.31 read on `MetricGroup.WittEquiv`). The case of `GaussSumWitt.wittEquiv_iff`, which
asks only that `k` be a field.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, §A.7.1, unnumbered.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, *On braided fusion categories I*, Lemma A.31.
Catalogue: qt-def-witt-equivalence. -/
theorem wittEquiv_iff_of_isAlgClosed {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    (G H : MetricGroup.{u} kˣ) :
    (G.WittEquiv H ↔ ∃ A B : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G ∧
      B.IsAnisotropicSubquotientOf H ∧ Nonempty (A.form.IsometryEquiv B.form)) ∧
    ∀ A B : MetricGroup.{u} kˣ, A.IsAnisotropicSubquotientOf G →
      B.IsAnisotropicSubquotientOf H → (G.WittEquiv H ↔ Nonempty (A.form.IsometryEquiv B.form)) :=
  wittEquiv_iff G H

end GaussSumWitt
