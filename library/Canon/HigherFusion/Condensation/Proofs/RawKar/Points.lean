import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.HigherFusion.Condensation.Proofs.RawKar.ObjectBaseChange

/-!
# Transformations out of copies of a diagram at the vertices

Coherent transformations out of one copy of a diagram for each vertex of the first index are the
families of transformations out of the diagram indexed by these vertices, naturally in the index.

## Main definitions

* `HigherFusion.Condensation.pointsPower A X`: the comparison with the powers.
* `HigherFusion.Condensation.verticesPower X`: the comparison for one point at each vertex.

## Main results

* `HigherFusion.Condensation.isIso_pointsPower`, `isIso_verticesPower`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} (A X : NUpleSimplicialSpace.{u} (n + 1))

/-- The copy of `A` at the vertex `j`. -/
noncomputable def pointsInclusion (k : Fin (n + 1) → SimplexCategory) (j : Fin ((k 0).len + 1)) :
    A ⟶ (vertexPoints.{u} n ⋙ tensorLeft A).obj k :=
  lift (𝟙 A) (constantAt (P := (vertexPoints.{u} n).obj k) (ULift.up j) A)

/-- A map of indices carries the copy at a vertex to the copy at its image. -/
theorem pointsInclusion_map {k k' : Fin (n + 1) → SimplexCategory} (φ : k ⟶ k')
    (j : Fin ((k 0).len + 1)) :
    pointsInclusion A k j ≫ (vertexPoints.{u} n ⋙ tensorLeft A).map φ =
      pointsInclusion A k' ((φ 0).toOrderHom j) := by
  change lift _ _ ≫ (A ◁ (vertexPoints.{u} n).map φ) = lift _ _
  rw [lift_whiskerLeft]
  congr 1

/-- The comparison of transformations out of copies of `A` with powers of those out of `A`. -/
noncomputable def pointsPower :
    mapsFrom (vertexPoints.{u} n ⋙ tensorLeft A) X ⟶ firstPower n (coherentNat A X) where
  app k := vertexPower.lift (op (k.unop 0))
    (fun j => coherentNat.precomp (pointsInclusion A k.unop j) X)
  naturality k k' φ := by
    refine vertexPower.hom_ext fun j => ?_
    change coherentNat.precomp ((vertexPoints.{u} n ⋙ tensorLeft A).map φ.unop) X ≫
        coherentNat.precomp (pointsInclusion A k'.unop j) X =
      coherentNat.precomp (pointsInclusion A k.unop ((φ.unop 0).toOrderHom j)) X
    exact (coherentNat.precomp_comp _ _ X).symm.trans
      (congrArg (fun t => coherentNat.precomp t X) (pointsInclusion_map A φ.unop j))

/-- Transformations out of copies are families of transformations. -/
instance isIso_pointsPower : IsIso (pointsPower A X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [NatTrans.isIso_iff_isIso_app]
  intro L
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext J z
    obtain ⟨⟨p, ⟨j⟩⟩, t, l⟩ := z
    exact congrArg (fun s => ((s j).1 m σ).app J (p, t, l)) h
  · intro ψ
    refine ⟨⟨fun m σ =>
      { app := fun J => ↾fun z => ((ψ z.1.2.down).1 m σ).app J ⟨z.1.1, z.2⟩
        naturality := fun J J' θ => by
          refine ConcreteCategory.hom_ext _ _ fun z => ?_
          exact NatTrans.naturality_apply ((ψ z.1.2.down).1 m σ) θ ⟨z.1.1, z.2⟩ }, ?_⟩, rfl⟩
    intro l m θ σ
    ext J z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((ψ z.1.2.down).2 l m θ σ) J)
      ⟨z.1.1, z.2⟩

/-- The points as copies of the unit. -/
noncomputable def pointsUnit (n : ℕ) : vertexPoints.{u} n ⟶
    vertexPoints.{u} n ⋙ tensorLeft (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) where
  app k := (λ_ ((vertexPoints.{u} n).obj k)).inv
  naturality _ _ φ := leftUnitor_inv_naturality ((vertexPoints.{u} n).map φ)

instance : IsIso (pointsUnit.{u} n) :=
  have : ∀ k, IsIso ((pointsUnit.{u} n).app k) := fun _ => Iso.isIso_inv _
  NatIso.isIso_of_isIso_app _

/-- The comparison of transformations out of one point at each vertex with powers. -/
noncomputable def verticesPower : mapsFrom (vertexPoints.{u} n) X ⟶
    firstPower n (coherentNat (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) X) :=
  mapsFromPrecomp (inv (pointsUnit n)) X ≫ pointsPower _ X

/-- Precomposition with an isomorphism of shapes is an isomorphism. -/
theorem isIso_mapsFromPrecomp {A B : (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} n}
    (α : A ⟶ B) [IsIso α] (C : NUpleSimplicialSpace.{u} n) : IsIso (mapsFromPrecomp α C) := by
  have : ∀ K, IsIso ((mapsFromPrecomp α C).app K) := fun K =>
    ⟨coherentNat.precomp ((inv α).app K.unop) C, by
      change coherentNat.precomp (α.app K.unop) C ≫ _ = 𝟙 _
      rw [← coherentNat.precomp_comp, ← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app,
        coherentNat.precomp_id], by
      change _ ≫ coherentNat.precomp (α.app K.unop) C = 𝟙 _
      rw [← coherentNat.precomp_comp, ← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app,
        coherentNat.precomp_id]⟩
  exact NatIso.isIso_of_isIso_app _

/-- Transformations out of one point at each vertex are families indexed by the vertices. -/
instance isIso_verticesPower : IsIso (verticesPower X) := by
  have := isIso_mapsFromPrecomp (inv (pointsUnit.{u} n)) X
  exact IsIso.comp_isIso

end HigherFusion.Condensation
