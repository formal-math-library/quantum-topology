/-
The cocone of a total section on the slice over a vertex with the property.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Total
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Elements

/-!
# Cocones on slices over vertices with the property

## Main results

* `Canon.RelativeExtension.isColimitCylinder_sliceCocone_of_prop`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  {p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)} {F : I ⥤ SSet.{u}} {P : X _⦋0⦌ → Prop}

/-- Over a vertex with the property the cocone of a total section is a colimit cocone, the
degenerate edge at the vertex being terminal in the slice. -/
theorem isColimitCylinder_sliceCocone_of_prop (Φ : PartialSection p F fun {_} _ ↦ True)
    {x : X _⦋0⦌} (hx : P x) {c : I} [SSet.Quasicategory (F.obj c)] (h : vertexObj p x ⟶ c) :
    SSet.IsColimitCylinder (sliceCocone p (P := P) Φ x h) (vertexValue p Φ x h) := by
  refine SSet.overVertex.isColimitCylinder_fullSlice hx (ι₁_comp_sliceCocone Φ x h) ?_
  have hdeg : ∀ (y : (RelativeExtension.over p c : SSet.{u}).obj (op ⦋1⦌)),
      y = (RelativeExtension.over p c : SSet.{u}).map (SimplexCategory.σ 0).op (mk p x h) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c y trivial)) := by
    rintro _ rfl
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id (vertexValue p Φ x h)) ?_
      ⟨SSet.Edge.InvStruct.invStructId _⟩
    exact (Φ.val_map (SimplexCategory.σ 0).op (mk p x h) trivial trivial).symm
  refine hdeg _ ?_
  let σ : (slice P x : SSet.{u}).obj (op ⦋1⦌) :=
    (slice P x : SSet.{u}).map (SimplexCategory.σ 0).op
      ⟨SSet.overVertex.idVertex x, SSet.overVertex.idVertex_mem hx⟩
  show (RelativeExtension.over p c : SSet.{u}).map (SSet.overVertex.collapseMap ⦋1⦌ _).op
      (extendOver p h σ) = _
  have hext : extendOver p h σ =
       (RelativeExtension.over p c : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
         (mk p x h) := by
    refine Eq.trans ?_ (map_mk _ _ _).symm
    obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op x
      (Subsingleton.elim (α := Fin 1) _ _)
    refine mk_congr (p := p) ?_ _ _ ?_
    · show X.map _ (X.map _ x) = X.map _ x
      rw [← X.map_comp_apply, ← op_comp]
      exact congrArg (fun g ↦ X.map (Quiver.Hom.op g) x)
        (SimplexCategory.isTerminalZero.hom_ext _ _)
    · rw [hq, ← Category.assoc, eqToHom_trans]
  refine (congrArg _ hext).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun g ↦ (RelativeExtension.over p c : SSet.{u}).map (Quiver.Hom.op g) (mk p x h))
    (SimplexCategory.isTerminalZero.hom_ext _ _)

end Canon.RelativeExtension
