import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure.Isotopy

/-!
# The geometric structure with isotopies represented by a family

The smooth sets of morphisms into a fixed family form a geometric structure with isotopies.
-/

open CategoryTheory Opposite StructuredManifoldSite

noncomputable section

namespace ComplementaryLemmas

variable {S : StructuredManifoldSite} {d : ℕ}

/-- The geometric structure with isotopies represented by a family `X`: over a family `W` it is the
smooth set of morphisms from `W` to `X`, without higher simplices, and points act by composition. -/
def representedStructure (j : S.CartesianEmbedding) (X : S.FEmb d) :
    GeometricStructureBar S d j where
  obj W := j.toFunctor.op ⋙ FEmb.barHom W X ⋙ Functor.const SimplexCategoryᵒᵖ
  act φ := (Functor.const SimplexCategoryᵒᵖ).map (↾fun ψ => φ.comp ψ)
  act_restrict a φ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun ψ =>
    (FEmb.BarPoint.restrict_comp (j.map a) φ ψ).symm
  act_id _ _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun ψ =>
    FEmb.BarPoint.id_comp ψ
  act_comp φ ψ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun χ =>
    FEmb.BarPoint.assoc φ ψ χ

end ComplementaryLemmas
