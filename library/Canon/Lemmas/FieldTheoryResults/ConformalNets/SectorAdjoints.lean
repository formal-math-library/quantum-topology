/-
Dualisable sectors have both adjoints in a reading.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.ReadingSector
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence
import Canon.Lemmas.VonNeumann.AdjunctionReverse
import Canon.Lemmas.VonNeumann.AdjunctionSeparable
import Canon.ConformalNet.Adjunction

/-!
# Dualisable sectors have both adjoints in a reading

Vertical fusions and vacuum sectors of defects between finite nets exist as separable sectors, so
in any reading a dualisable separable sector has one separable sector as adjoint on both sides,
the adjoint operators of unit and counit giving the second side.

## Main results

* `FieldTheoryResults.ConformalNets.SectorReading.exists_adjoints`: the two adjunctions.
-/

open CategoryTheory Bicategory VonNeumannAlgebra ConformalNet

universe w v u

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

namespace SectorReading

variable {A B : FiniteNet} {W : Type u} [Bicategory.{w, v} W] (Φ : SectorReading A B W)
  {D E : Defect A B}

/-- **A dualisable sector has both adjoints**, given by one separable sector. -/
theorem exists_adjoints (H : DefectSector D E) (h : H.sector.IsDualizable) :
    ∃ K : DefectSector E D, Nonempty (Bicategory.Adjunction (Φ.two K) (Φ.two H)) ∧
      Nonempty (Bicategory.Adjunction (Φ.two H) (Φ.two K)) := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  obtain ⟨b⟩ := a.nonempty_symm
  have := D.separable standard
  have := E.separable standard
  exact ⟨⟨K, a.separableSpace'⟩,
    Φ.nonempty_adjunction exists_defectSector_fusion exists_defectSector_vacuum a,
    Φ.nonempty_adjunction (K := H) (H := ⟨K, a.separableSpace'⟩) exists_defectSector_fusion
      exists_defectSector_vacuum b⟩

end SectorReading

end FieldTheoryResults.ConformalNets
