/-
Existence of the composition and identity operations of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationParts
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# The operations of the 3-category of conformal nets exist

Standard forms of the separable algebras, a fusion built on separable vacuum sectors, a vacuum
sector on each standard form, vertical and horizontal fusions over the chosen standard forms and the
two identity sectors make up a choice of operations, once fusions of defects over finite nets are
defects.

## Main results

* `FieldTheoryResults.ConformalNets.nonempty_operations_of_isDefect`: the choice of operations.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

/-- **A choice of operations exists** once fusions of defects over finite nets are defects. -/
theorem nonempty_operations_of_isDefect
    (h : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C) {F : BicolouredNet A.net C.net},
      Nonempty (BicolouredNet.Fusion D.net E.net F) → F.IsDefect) :
    Nonempty Operations := by
  classical
  have hmid : ∀ N : FiniteNet, Nonempty (StandardForm (N.net.alg gluingInterval).alg) := fun N =>
    have := N.isConformal.separable gluingInterval
    nonempty_standardForm _
  let mid := fun N => (hmid N).some
  have hstd : ∀ {A B : FiniteNet} (D : Defect A B),
      Nonempty (StandardForm (D.net.alg standard).alg) := fun D =>
    have := D.separable standard
    nonempty_standardForm _
  let std := fun {A B : FiniteNet} (D : Defect A B) => (hstd D).some
  have hcomp : ∀ {A B C : FiniteNet} (D : Defect A B) (E : Defect B C),
      ∃ F : Defect A C, Nonempty (BicolouredNet.Fusion D.net E.net F.net) := fun D E => by
    obtain ⟨F, hF, hs⟩ := exists_separable_fusion D E
    exact ⟨⟨F, h D E hF, hs⟩, hF⟩
  choose comp fus using @hcomp
  choose vac vacIso hvac using fun {A B : FiniteNet} (D : Defect A B) =>
    exists_vacuum_identified D (std D)
  choose vert hvert using fun {A B : FiniteNet} {D E F : Defect A B} (H : DefectSector D E)
    (K : DefectSector E F) => exists_verticalFusion (std E) H K
  choose hor hhor using fun {A B C : FiniteNet} {D D' : Defect A B} {E E' : Defect B C}
    (H : DefectSector D D') (K : DefectSector E E') =>
      exists_horizontalFusion_over (mid B) (fus D E).some (fus D' E').some H K
  choose lu hlu using fun {A B : FiniteNet} (D : Defect A B) =>
    exists_leftIdentity (fus (Defect.identity A) D).some
  choose ru hru using fun {A B : FiniteNet} (D : Defect A B) =>
    exists_rightIdentity (fus D (Defect.identity B)).some
  exact ⟨{
    middle := mid
    standard := fun D => std D
    comp := fun D E => comp D E
    fusion := fun D E => (fus D E).some
    vacuum := fun D => vac D
    vacuumIso := fun D => vacIso D
    isBimoduleUnitary_vacuumIso := fun D => hvac D
    vertical := fun H K => vert H K
    verticalFusion := fun H K => (hvert H K).some
    horizontal := fun H K => hor H K
    horizontalFusion := fun H K => (hhor H K).some
    leftUnit := fun D => lu D
    isLeftIdentity_leftUnit := fun D => hlu D
    rightUnit := fun D => ru D
    isRightIdentity_rightUnit := fun D => hru D }⟩

end FieldTheoryResults.ConformalNets

end
