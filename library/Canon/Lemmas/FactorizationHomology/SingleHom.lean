/-
The morphism of one-member families of surfaces that an embedding is.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# One-member families

* `FactorizationHomology.Mfld2Op.singleHom j`: an embedding of surfaces as a morphism of
  one-member families.
-/

universe w

open CategoryTheory InfinityCat

namespace FactorizationHomology

variable {s : Bool}

/-- The morphism between the one-member families of two surfaces that an embedding is. -/
noncomputable def Mfld2Op.singleHom {S T : Surface.{w} s} (j : S ⟶ T) :
    OperadicNerve.Fam.singleObj (Surface.forget.{w} s) (Surface.continuous_comp.{w} s) S ⟶
      OperadicNerve.Fam.singleObj _ _ T :=
  OperadicNerve.Fam.Hom.ofCopies (fun _ => 0) (fun _ : Fin 1 => j)
    (fun _ => Surface.Hom.injective j) (fun i i' h => absurd (Subsingleton.elim i i') h)

end FactorizationHomology
