/-
Symmetric monoidal functors on manifolds in the operadic model.
-/
import Canon.HomologyTheories.Proofs.Model.DiskVertex
import Canon.HomologyTheories.Proofs.Model.Iso
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Symmetric monoidal functors in the operadic model

The isomorphism of `MfldOp n` with the operadic nerve of `MfldCat n` carries coCartesian edges to
coCartesian edges, so symmetric monoidal functors on the two correspond; and a functor on
manifolds whose restriction to disks is symmetric monoidal sends the coCartesian edges between
families of disks to coCartesian edges.

* `HomologyTheories.isSymMonFunctor_of_operadicIso`: symmetric monoidality in the operadic model
  gives it on `MfldOp n`.
* `HomologyTheories.isDiskVertex_operadicIso_inv`: the families of disks in the operadic model.
* `HomologyTheories.isCoCartesianEdge_app_of_isDiskVertex`,
  `HomologyTheories.isCoCartesianEdge_app_operadic_edge`: coCartesian edges between families of
  disks, in both models.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- An edge is coCartesian in the operadic model as soon as the edge it corresponds to in
`MfldOp n` is. -/
theorem isCoCartesianEdge_operadicIso_hom_app {e : (MfldOp.{u} n) _⦋1⦌}
    (he : IsCoCartesianEdge (MfldOp.proj n) e) :
    IsCoCartesianEdge (OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp)
      ((operadicIso n).hom.app _ e) :=
  have sq : IsPullback (operadicIso.{u} n).inv
      (OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp) (MfldOp.proj n) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [operadicIso_inv_comp_proj, Category.comp_id]⟩
  IsCoCartesianEdge.of_isPullback sq
    (by rwa [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id])

/-- An edge is coCartesian in `MfldOp n` as soon as the edge it corresponds to in the operadic
model is. -/
theorem isCoCartesianEdge_operadicIso_inv_app
    {e : (InfinityCat.OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp) _⦋1⦌}
    (he : IsCoCartesianEdge (OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp) e) :
    IsCoCartesianEdge (MfldOp.proj n) ((operadicIso n).inv.app _ e) :=
  have sq : IsPullback (operadicIso.{u} n).hom (MfldOp.proj n)
      (OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [operadicIso_hom_comp_proj, Category.comp_id]⟩
  IsCoCartesianEdge.of_isPullback sq
    (by rwa [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id])

/-- A map out of `MfldOp n` that is a symmetric monoidal functor in the operadic model is one. -/
theorem isSymMonFunctor_of_operadicIso {F : MfldOp.{u} n ⟶ V}
    (h : IsSymMonFunctor (OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp) q
      ((operadicIso n).inv ≫ F)) : IsSymMonFunctor (MfldOp.proj n) q F := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [← cancel_epi (operadicIso n).inv, ← Category.assoc, h.1, operadicIso_inv_comp_proj]
  · have h' := h.2 _ (isCoCartesianEdge_operadicIso_hom_app he)
    rwa [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id_assoc] at h'

/-- The isomorphism carries the vertices of families of disks to the families whose members are
disjoint unions of disks. -/
theorem isDiskVertex_operadicIso_inv
    (v : (InfinityCat.OperadicNerve (MfldCat.forget.{u} n) MfldCat.continuous_comp) _⦋0⦌) :
    IsDiskVertex n ((operadicIso n).inv.app _ v) ↔
      ∀ i, MfldCat.IsDiskUnion ((OperadicNerve.family v).2 i) := by
  rw [← family_operadicIso_inv_app v]
  exact Iff.rfl

/-- A map out of `MfldOp n` whose restriction to disks is a symmetric monoidal functor sends the
coCartesian edges between families of disks to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isDiskVertex {F : MfldOp.{u} n ⟶ V}
    (hF : IsSymMonFunctor ((DiskOp n).ι ≫ MfldOp.proj n) q ((DiskOp n).ι ≫ F))
    (e : (MfldOp.{u} n) _⦋1⦌) (he : IsCoCartesianEdge (MfldOp.proj n) e)
    (h₁ : IsDiskVertex n ((MfldOp.{u} n).δ 1 e)) (h₀ : IsDiskVertex n ((MfldOp.{u} n).δ 0 e)) :
    IsCoCartesianEdge q (F.app _ e) :=
  hF.2 ⟨e, MfldOp.edge_mem_diskOp e ((mem_diskOp_iff_isDiskVertex n _).2 h₁)
    ((mem_diskOp_iff_isDiskVertex n _).2 h₀)⟩
    (isCoCartesianEdge_fullSubcomplex_ι_comp (MfldOp.proj n) _ _ he)

/-- A map out of `MfldOp n` whose restriction to disks is a symmetric monoidal functor sends, in
the operadic model, the coCartesian edges of morphisms between families of disks to coCartesian
edges. -/
theorem isCoCartesianEdge_app_operadic_edge {F : MfldOp.{u} n ⟶ V}
    (hF : IsSymMonFunctor ((DiskOp n).ι ≫ MfldOp.proj n) q ((DiskOp n).ι ≫ F))
    {X Y : OperadicNerve.Fam (MfldCat.forget.{u} n) MfldCat.continuous_comp} (f : X ⟶ Y)
    (hX : ∀ i, MfldCat.IsDiskUnion (X.2 i)) (hY : ∀ j, MfldCat.IsDiskUnion (Y.2 j))
    (hf : IsCoCartesianEdge (OperadicNerve.proj (MfldCat.forget n) MfldCat.continuous_comp)
      (OperadicNerve.edge f)) :
    IsCoCartesianEdge q (((operadicIso n).inv ≫ F).app _ (OperadicNerve.edge f)) := by
  refine isCoCartesianEdge_app_of_isDiskVertex hF
    ((operadicIso n).inv.app _ (OperadicNerve.edge f))
    (isCoCartesianEdge_operadicIso_inv_app hf) ?_ ?_
  · rw [← SSet.δ_naturality_apply, OperadicNerve.δ_one_edge]
    exact (isDiskVertex_operadicIso_inv _).2 hX
  · rw [← SSet.δ_naturality_apply, OperadicNerve.δ_zero_edge]
    exact (isDiskVertex_operadicIso_inv _).2 hY

end HomologyTheories

end
