import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit

universe u

open CategoryTheory Limits Simplicial

noncomputable section

namespace SSet

variable {C O : SSet.{u}}

/-- `A : O^⊗ → C^⊗` is a *trivial* algebra: for every edge `e : 0 → X` of `O^⊗` out of a vertex
over `⟨0⟩`, `A(e) : A(0) → A(X)` exhibits `A(X)` as a unit object: `A(0)` lies over `⟨0⟩`, and for
every inert `g : A(X) → C'` with `C'` over `⟨1⟩` and every composite `h` of `A(e)` and `g` (a
2-simplex with faces `A(e)`, `h`, `g`), `h`, read through `Δ¹ ≅ (Δ⁰)▷` as a diagram in `C^⊗_act`,
is an operadic `q`-colimit diagram (`IsOperadicColimitDiagram`). Our form: the source clause is
asked for every `e` (HA 3.2.1.1 asks it only under an inert edge to a colour); `φ` and `p` are
quantified universally; their existence is not proved here.
Clause (1) is asked for every such edge, also where no inert edge from A(X) reaches a colour.
Clause (2) is universal in φ and p; that such φ and p exist is not proved here.
The regime of HA 3.2.1.7 (`q` a fibration of ∞-operads, `O^⊗` unital, `A ∈ Alg_{/O}(C)`) is not
imposed here. Not claimed: that this agrees with `IsTrivialAlgebra` (every `A(e)` `q`-coCartesian)
when `q` has unit objects (HA Remark 3.2.1.4).
See more: Lurie, Higher Algebra, Definition 3.2.1.7.
Catalogue: ht-def-trivial-algebra-object. -/
def IsTrivialAlgebraObject (q : C ⟶ O) (pO : O ⟶ finPointedNerve.{u}) (A : O ⟶ C) : Prop :=
  ∀ e : O _⦋1⦌, pO.app _ (O.δ 1 e) = finStarVertex 0 →
    pO.app _ (q.app _ (C.δ 1 (A.app _ e))) = finStarVertex 0 ∧
    ∀ s : C _⦋2⦌, C.δ 2 s = A.app _ e → IsInertOver (q ≫ pO) (C.δ 0 s) →
      pO.app _ (q.app _ (C.δ 0 (C.δ 0 s))) = finStarVertex 1 →
      ∀ (φ : rightCone (Δ[0] : SSet.{u}) ≅ Δ[1])
        (p : rightCone Δ[0] ⟶ (activeSubcategory (q ≫ pO) : SSet.{u})),
        p ≫ (activeSubcategory (q ≫ pO)).ι = φ.hom ≫ yonedaEquiv.symm (C.δ 1 s) →
        IsOperadicColimitDiagram pO q p

end SSet
