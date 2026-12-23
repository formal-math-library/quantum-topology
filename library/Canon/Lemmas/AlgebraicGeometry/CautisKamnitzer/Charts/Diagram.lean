import Canon.AlgebraicGeometry.CautisKamnitzer.Charts
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.RatioFinite
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Localizing

/-!
# The cover of `Y_n` by stack charts has localising restrictions

So the diagram of `Y_n`, and with it those of the products, is Noetherian with flat restrictions.

## Main results

* the instance `GradedRingDiagram.IsLocalizing (chartDiagram hn d w)`.
-/

open AlgebraicGeometry

noncomputable section

namespace CautisKamnitzer

variable {N n : ℕ}

/-- A set of charts gives a non-empty set of frames. -/
theorem nonempty_chartFrames (hn : n ≤ N) (U : ChartSet n) : (chartFrames hn U).Nonempty :=
  U.2.image _

instance isLocalizing_chartDiagram (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) :
    GradedRingDiagram.IsLocalizing (chartDiagram hn d w) where
  finiteType U :=
    finiteType_of_isUniversalFor (nonempty_chartFrames hn U) (isUniversalFor_chartChain hn U)
  exists_away {U V} h := by
    obtain ⟨φ, g, hφ, hg⟩ := (isUniversalFor_chartChain hn U).exists_isLocalizationAway
      (isUniversalFor_chartChain hn V) (nonempty_chartFrames hn U) (Finset.image_subset_image h)
    obtain rfl : φ = chartRes hn h :=
      (isUniversalFor_chartChain hn U).algHom_ext (hφ.trans (map_chartRes hn h).symm)
    exact ⟨g, hg⟩

end CautisKamnitzer
