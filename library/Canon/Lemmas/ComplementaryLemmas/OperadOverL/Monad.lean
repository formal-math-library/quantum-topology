import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL

/-!
# Identities and composites of homomorphisms of algebras over an operad
-/

universe u v w

open CategoryTheory CoordinateFree

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : OperadOverL.{u, w} U}

namespace OperadOverL

variable {X Y Z : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}

/-- The identity is a map of `C`-algebras. -/
theorem isHom_id (a : C.Action X) : IsHom a a (𝟙 X) := fun _ _ _ _ _ => rfl

/-- Maps of `C`-algebras compose. -/
theorem IsHom.comp {a : C.Action X} {b : C.Action Y} {c : C.Action Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsHom a b f) (hg : IsHom b c g) : IsHom a c (f ≫ g) := fun o V W hW x =>
  (congrArg (g.hom.map W) (hf o V W hW x)).trans (hg o V W hW _)

end OperadOverL

open OperadOverL

end ComplementaryLemmas
