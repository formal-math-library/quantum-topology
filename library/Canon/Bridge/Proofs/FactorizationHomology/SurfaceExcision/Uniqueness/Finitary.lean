/-
Transformations invertible on a class closed under decomposition, on the finitary surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Finitary
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Assembly

/-!
# Uniqueness on the finitary surfaces

When the surfaces at which a transformation of symmetric monoidal functors is invertible are
closed under decomposition, they contain the finitary ones, so the functors are equivalent over
finite pointed sets on the finitary surfaces.

## Main results

* `FactorizationHomology.Bridge.areNaturallyEquivalentOver_finitary_of_isDecompositionClosed`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {F G : (Mfld2Op.{u} s).1 ⟶ V}

/-- A transformation over finite pointed sets between symmetric monoidal functors on surfaces,
the surfaces at which it is invertible being closed under decomposition, makes the functors
equivalent on the finitary surfaces. -/
theorem areNaturallyEquivalentOver_finitary_of_isDecompositionClosed [hV : IsSymmetricMonoidal q]
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F) (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (h : (Mfld2Op.{u} s).1 ⊗ Δ[1] ⟶ V) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hq : h ≫ q = fst _ _ ≫ (Mfld2Op.{u} s).2)
    (hdec : IsDecompositionClosed fun M : Surface.{u} s =>
      IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt M)))) :
    AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
      ((Mfld2Op.finitary.{u} s).ι ≫ F) :=
  areNaturallyEquivalentOver_finitary_of_forall_pt h h₀ h₁ hq hF hG fun M hM =>
    hdec.of_isFinitary M hM

end FactorizationHomology.Bridge
