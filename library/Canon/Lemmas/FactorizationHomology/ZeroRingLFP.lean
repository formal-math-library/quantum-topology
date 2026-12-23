/-
The zero algebra as a factorization homology in the locally finitely presentable categories.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraLFP
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.FactorizationHomology.ZeroRingDisks
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.VertexExtensionSlice
import Canon.Lemmas.PrOperad.Simplices
import Canon.Lemmas.PrOperad.ZeroRingLFP

/-!
# The zero algebra in the locally finitely presentable categories, over the zero ring

* `FactorizationHomology.isFactorizationHomology_zeroAlgebraLFP`: over the zero ring the zero
  algebra is a factorization homology with values in `PrTensor.LFPOp k`.
* `FactorizationHomology.sendsAttachmentsTo_zeroAlgebraLFP`: over any ring it sends the attachment
  of discs along every collar to the zero category acting on itself.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite InfinityCat PrTensor

noncomputable section

namespace FactorizationHomology

variable (k : Type w) [CommRing k]

/-- Over the zero ring the zero algebra is a factorization homology computed in the locally
finitely presentable categories. -/
theorem isFactorizationHomology_zeroAlgebraLFP [Subsingleton k] :
    IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ zeroAlgebraLFP k false ≫ (LFPOp.{w} k).ι)
        (PrCat.zero.{w} k) (Iso.refl _) ∧
      IsDiskAlgebra false false ((LFPOp.{w} k).ι ≫ PrOp.proj k)
          ((Disk2Op.{w + 1} false false).ι ≫ zeroAlgebraLFP k false) ∧
        IsSymMonFunctor (Mfld2Op.{w + 1} false).2 ((LFPOp.{w} k).ι ≫ PrOp.proj k)
            (zeroAlgebraLFP k false) ∧
          IsLeftKanExtendedFromDisk2.{w + 1, w} false false ((LFPOp.{w} k).ι ≫ PrOp.proj k)
            (zeroAlgebraLFP k false) := by
  have hp : zeroAlgebraLFP k false ≫ (LFPOp.{w} k).ι ≫ PrOp.proj k =
      (Mfld2Op.{w + 1} false).2 := by
    rw [← Category.assoc, zeroAlgebraLFP_ι, zeroAlgebra_comp_proj]
  refine ⟨?_, ⟨LFPOp.isSymmetricMonoidal_proj_zeroRing, ?_,
      fun _ _ => LFPOp.isCoCartesianEdge_proj_zeroRing _⟩,
    ⟨hp, fun _ _ => LFPOp.isCoCartesianEdge_proj_zeroRing _⟩, fun T _ => ?_⟩
  · rw [zeroAlgebraLFP_ι]
    exact isDiskAlgebraOf_zeroAlgebra k
  · rw [Category.assoc, hp]
  let m := Mfld2Op.vertex T
  have hR : (subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false) m ≫
      (underlying (Mfld2Op.{w + 1} false).2).ι ≫ zeroAlgebraLFP k false) ≫
        (LFPOp.{w} k).ι ≫ PrOp.proj k = SSet.const (NFin.pt 1) := by
    simp only [Category.assoc]
    rw [hp, fibre_ι_comp, SSet.comp_const]
  let h := SSet.Subcomplex.lift _ (range_le_fibre _ _ _ hR)
  have hh : h ≫ (underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k)).ι = _ := SSet.Subcomplex.lift_ι _ _
  have hm : (zeroAlgebraLFP k false).app _ m.1 ∈
      (underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun f => f.app (op ⦋0⦌) m.1) hp).trans
      ((vertex_mem_fibre_iff _ _ _).1 m.2))
  refine ⟨h, ⟨_, hm⟩, hh, rfl, (LFPOp.extendsFromVertices_fibre 1).isColimitCocone ?_⟩
  rw [← cancel_mono (underlying ((LFPOp.{w} k).ι ≫ PrOp.proj k)).ι, Category.assoc, hh]
  exact (ι₁_cocone_preimage_comp (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false) m
    (zeroAlgebraLFP k false)).trans rfl

/-- The zero algebra sends the attachment of discs along every collar to the zero category acting
on itself. -/
theorem sendsAttachmentsTo_zeroAlgebraLFP {S : Surface.{w + 1} false}
    (c : Surface.plane.{w + 1} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    SendsAttachmentsTo (zeroAlgebraLFP k false ≫ (LFPOp.{w} k).ι) c (PrCat.zero.{w} k)
      (PrCat.zero k) := by
  rw [zeroAlgebraLFP_ι]
  have tensor : IsCocontinuousMultilinear k
      (PrOp.Fam.uncurry₂ (curriedTensor (PrCat.zero.{w} k).carrier)) :=
    fun i _ => by fin_cases i <;> exact PrCat.additive_linear_preservesColimits_zero k _
  have act : IsCocontinuousMultilinear k (PrOp.Fam.uncurry₂
      (MonoidalRightAction.curriedAction (PrCat.zero.{w} k).carrier
        (PrCat.zero.{w} k).carrier).flip) :=
    fun i _ => by fin_cases i <;> exact PrCat.additive_linear_preservesColimits_zero k _
  refine ⟨hc, ⟨tensor, act,
    ⟨_, 𝟙 _, ?_, _, 𝟙 _, PrOp.Fam.actionAssocCell _ _ tensor act, ?_, ?_,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    _, 𝟙 _, Groupoid.inv (PrOp.Fam.actionUnitCell _ _ act), ?_, ?_, Category.comp_id _⟩,
    tensor, ?_, ?_⟩ <;>
    exact zeroAlgebra_app_triangle _ _ _ (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ _
      (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> first | rfl | exact PrOp.Fam.Hom.index_proj _ _ _)

end FactorizationHomology

end
