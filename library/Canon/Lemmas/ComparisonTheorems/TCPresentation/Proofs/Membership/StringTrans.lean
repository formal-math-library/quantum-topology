/-
The natural family of maps from the anchored strings to the Γ-object of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.FirstLevels
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringLabelling
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.EndUniversal

/-!
# The maps from the strings of the Morita 3-category to the composite algebras

The vertices of the space of normal strings of the Morita 3-category are points of the `Γ`-object of
composite algebras, naturally.  The first algebras of these points are those of the first level
diagrams.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.vertexPoint_mem_range`: the points are points of the `Γ`-object of
  composite algebras.
* `ComparisonTheorems.TCPresentation.algebraTrans`: the natural family of maps.
* `ComparisonTheorems.TCPresentation.writesLevels_algebraTrans`: it writes level diagrams.
-/

universe w

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge MonoidalCategory
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace ComparisonTheorems.TCPresentation

open Points StrongArrows

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}

/-- The point of a vertex of the space of normal strings is a point of the `Γ`-object of composite
algebras. -/
theorem vertexPoint_mem_range (hι : IsAlgRowsEmbedding (rexProj k) ι) {γ : Canon.SegalGamma}
    {K : Fin 3 → SimplexCategory} (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    vertexPoint z ∈ Set.range (((ι.app γ.card).app (op K)).app (op ⦋0⦌)) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  have hX := isNormal_of_comp_eq h
  obtain ⟨y, hy⟩ := exists_point_eq_stringFamily hι (K := K) X hX fun v => (V v).2.1
  exact ⟨y, (eq_ambientPoint hι hy).trans (vertexPoint_eq h hX).symm⟩

variable (hι : IsAlgRowsEmbedding (rexProj k) ι)

include hι

/-- The vertices of the `Γ`-object of composite algebras are points of the ambient `Γ`-object. -/
theorem injective_app_embedding (m : SegalGamma) (K : Fin 3 → SimplexCategory) :
    Function.Injective (((ι.app m).app (op K)).app (op ⦋0⦌)) := by
  have := (hι m K).1
  exact (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 this) (op ⦋0⦌))

/-- **The strings of the Morita 3-category map to the composite algebras**: the natural family of
maps that sends the vertices to their points. -/
def algebraTrans : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y) :=
  stringTrans ι (injective_app_embedding hι) fun _ _ z => vertexPoint_mem_range hι z

/-- The values of the family of maps. -/
theorem app_algebraTrans {γ : Canon.SegalGamma} {K : Fin 3 → SimplexCategory}
    (x : ((normalMorita k).stringSpace.anchored.obj (γ, op K)) _⦋0⦌) :
    ((ι.app γ.card).app (op K)).app (op ⦋0⦌)
      (((algebraTrans hι).app (γ, op K)).app (op ⦋0⦌) x) = vertexPoint x.1 :=
  app_stringTrans ι (injective_app_embedding hι) (fun _ _ z => vertexPoint_mem_range hι z) x

/-- The first algebras of the values are those of the first level diagrams. -/
theorem writesLevels_algebraTrans : WritesLevels ι (algebraTrans hι) := fun K x => by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain x.1)
  have hX := isNormal_of_comp_eq h
  have e := (app_algebraTrans hι x).trans (vertexPoint_eq h hX)
  have hV : V 0 = firstLevel x :=
    congrFun (congrArg Sigma.fst (Functor.congr_obj h (0 : Fin ((K 2).len + 1)))) 0
  rw [← hV]
  refine firstAlgebra_comp_firstNerve (X := X) (hX := hX) ?_
  exact (congrArg (fun y => family (StrongArrows.chainMap y)) e).trans (family_stringPoint X hX)

end ComparisonTheorems.TCPresentation
