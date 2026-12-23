/-
The readings of the closed and of the marked surface, and the reductions that they give.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Universal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ClosedEndomorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureReading
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.ClosedSurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Loops

/-!
# The readings of the closed and of the marked surface

The value of a closed surface is read as a factorization homology of its copy, and the value of the
surface with a marked point as a universal shift of the looped action at the puncture and the
braided module category of the marked plane, taking the inserted objects to those of the
pushforward.

* `FactorizationHomology.Bridge.ClosedReading`
* `FactorizationHomology.Bridge.MarkedPointReading`
-/

universe w

open CategoryTheory Limits MonoidalCategory
open Canon (DiscEmbeddings PresentableLinearCategory)

noncomputable section

namespace FactorizationHomology.Bridge

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {S : Surface.{w + 1} false} [BoundarylessManifold S.corners S] {M₀ : Type} [TopologicalSpace M₀]
  (h : S ≃ₜ M₀)

/-- The category `D` and its object `OS` are a factorization homology of the copy of the surface
with its distinguished object. -/
def ClosedReading (D : Pr.{w, w, w + 1} k) (OS : D.carrier) : Prop :=
  letI := balancedBraided hθ
  ∃ ν : Canon.DiscCocone k A.carrier (ofPr D).carrier (copyOrientation S h),
    ν.IsFactorizationHomology ∧ Nonempty (ν.distinguished ≅ OS)

/-- The category `D` with the functor `i` is a universal shift of the looped action on the
punctured copy and the braided module category `(𝕄, EM)`, with `i` at the distinguished object. -/
def MarkedPointReading {E : Type (w + 1)} [Category.{w} E] [Preadditive E] [Linear k E]
    {act : A.carrier ⥤ E ⥤ E} [act.Monoidal] (L : Canon.LoopedAction act) (O : E)
    {𝕄 : Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier 𝕄.carrier]
    (EM : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier) (D : Pr.{w, w, w + 1} k)
    (i : 𝕄.carrier ⥤ D.carrier) : Prop :=
  letI := leftActionOfRight A.carrier 𝕄.carrier
  letI := loopsOfRight EM
  ∃ Q : MarkedShift (moduleAttachments 𝕄.carrier L) k D.carrier,
    Q.IsUniversal ∧ Nonempty (Q.functor.obj O ≅ i)

end FactorizationHomology.Bridge

end
