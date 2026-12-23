/-
Ordered diagrams in slices, collapsed to their cones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscDescentProof
import Canon.HomologyTheories.Proofs.Descent.OrderSlice

/-!
# Ordered diagrams in slices and their cones

Along a map out of a coherent nerve that carries the chains of a diagram in an ordered set to
those of a map out of its nerve, the diagram in a slice collapses to its cone; the full slices
pull back to full slices.

## Main results

* `HomologyTheories.orderSlim_sliceMap_slimCocone`
* `HomologyTheories.preimage_sliceMap_fullSlice`
* `HomologyTheories.isColimitCylinder_fullSlice_of_isIso`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open InfinityCat.altSliceOver (slimCocone)
open SSet.overVertex (fullSlice)

universe u

noncomputable section

namespace HomologyTheories

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  {X : Type (u + 1)} [Preorder X] (F : X ⥤ C) (a : X)
  {T : Type (u + 1)} [Category.{u + 1} T] (f : T ⥤ X) (hle : ∀ t, f.obj t ≤ a)
  {W : SSet.{u + 1}} (θ : SimplicialNerve C ⟶ W) (Φ : CategoryTheory.nerve X ⟶ W)

/-- If a map out of a coherent nerve carries the chains of a diagram to a map out of the nerve of
its ordered set, it carries the diagram in the slice, collapsed, to the cone of the diagram. -/
theorem orderSlim_sliceMap_slimCocone
    (hΦ : ∀ (m : SimplexCategoryᵒᵖ) (c : (CategoryTheory.nerve X).obj m),
      θ.app m ((CoherentNerve.ofNerve C).app m (c ⋙ F)) = Φ.app m c) :
    orderSlim F a f hle ▷ Δ[1] ≫ SSet.overVertex.sliceMap θ _ ▷ Δ[1] ≫ slimCocone _ =
      SSet.coneChain f a hle ≫ Φ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, e⟩ ↦ ?_
  let g : m.unop ⟶ ⦋m.unop.len + 1⦌ := SSet.overVertex.initialFace m.unop ≫
    SSet.overVertex.collapseExtend (SSet.stdSimplex.objEquiv e)
  show W.map _ (W.map _ (θ.app _
    ((CoherentNerve.ofNerve C).app (op ⦋m.unop.len + 1⦌) (chainTop a f hle t ⋙ F)))) = Φ.app m _
  refine (congrArg (fun z ↦ W.map _ (W.map _ z))
    (hΦ (op ⦋m.unop.len + 1⦌) (chainTop a f hle t))).trans ?_
  refine (W.map_comp_apply _ _ _).symm.trans ?_
  refine (NatTrans.naturality_apply Φ g.op _).symm.trans ?_
  refine congrArg (Φ.app m) (SSet.chain_ext fun i ↦ ?_)
  show (chainTop a f hle t).obj ((SSet.overVertex.collapseExtend
      (SSet.stdSimplex.objEquiv e)).toOrderHom i.castSucc) =
    if (SSet.stdSimplex.objEquiv e).toOrderHom i = 0 then f.obj (t.obj i) else a
  rw [SSet.overVertex.collapseExtend_castSucc]
  split_ifs
  exacts [chainTop_castSucc a f hle t i, chainTop_last a f hle t]

/-- Along a map out of a coherent nerve that pulls a part back to the full part on some
vertices, the part over it of the slice pulls back to the full slice on these vertices. -/
theorem preimage_sliceMap_fullSlice (θ : SimplicialNerve C ⟶ W) {D : W.Subcomplex}
    {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
    (hD : D.preimage θ = (SimplicialNerve C).fullSubcomplex_o Q)
    (x : (SimplicialNerve C) _⦋0⦌) :
    (D.preimage (SSet.overVertex.forget (θ.app _ x))).preimage (SSet.overVertex.sliceMap θ x) =
      fullSlice x Q := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ ?_)
  have hn : (SSet.overVertex.forget (θ.app _ x)).app m
      ((SSet.overVertex.sliceMap θ x).app m σ) = θ.app m ((SSet.overVertex.forget x).app m σ) :=
    (NatTrans.naturality_apply θ _ σ.1).symm
  refine (Iff.of_eq (congrArg (· ∈ D.obj m) hn)).trans ?_
  refine (Iff.of_eq (congrArg (fun A : (SimplicialNerve C).Subcomplex ↦
    (SSet.overVertex.forget x).app m σ ∈ A.obj m) hD)).trans ?_
  exact ⟨SSet.coneSlice.mem_fullSlice_of_forget_mem, SSet.coneSlice.forget_mem_fullSubcomplex⟩

/-- A colimit cylinder on the part over a full subcomplex of the slice transports along an
isomorphism out of a coherent nerve. -/
theorem isColimitCylinder_fullSlice_of_isIso (θ : SimplicialNerve C ⟶ W) [IsIso θ]
    {D : W.Subcomplex} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}
    (hD : D.preimage θ = (SimplicialNerve C).fullSubcomplex_o Q)
    (x : (SimplicialNerve C) _⦋0⦌) {Y : SSet.{u + 1}} [SSet.Quasicategory Y]
    {k : SSet.overVertex (θ.app _ x) ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (h : SSet.IsColimitCylinder
      ((D.preimage (SSet.overVertex.forget (θ.app _ x))).ι ▷ Δ[1] ≫ k) z) :
    SSet.IsColimitCylinder
      ((fullSlice x Q).ι ▷ Δ[1] ≫ SSet.overVertex.sliceMap θ x ▷ Δ[1] ≫ k) z :=
  FactorizationHomology.Bridge.isColimitCylinder_preimage_of_isIso
    (SSet.overVertex.sliceMap θ x) (preimage_sliceMap_fullSlice θ hD x) h

end HomologyTheories

end
