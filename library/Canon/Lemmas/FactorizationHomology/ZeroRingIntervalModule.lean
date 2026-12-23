/-
The zero category as the module category of a collar over the zero ring.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.FactorizationHomology.ZeroRingDisks
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.VertexExtensionSlice
import Canon.Lemmas.PrOperad.Simplices
import Canon.Lemmas.PrOperad.ZeroRingMonoidal

/-!
# Module categories over the zero ring

* `FactorizationHomology.isIntervalModuleOf_zeroAlgebra`: over the zero ring the zero category is
  the module category of every collar of a small surface.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite InfinityCat PrTensor

noncomputable section

namespace FactorizationHomology

/-- Over the zero ring, whose modules form the zero category, the zero algebra is a
factorization homology, and along every collar of a small surface the zero category acting on
itself is its module category. -/
theorem isIntervalModuleOf_zeroAlgebra (k : Type w) [CommRing k] [Subsingleton k]
    {S : Surface.{w + 1} false} [Small.{w} S] (c : Surface.plane.{w + 1} false ⟶ S)
    (hc : Surface.IsProperAtEnd c) :
    IsIntervalModuleOf (zeroAlgebra k false) c (PrCat.zero.{w} k) (Iso.refl _)
      (PrCat.zero k) := by
  have hfh : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ zeroAlgebra k false)
      (PrCat.zero.{w} k) (Iso.refl _) ∧
        IsSymMonFunctor (Mfld2Op.{w + 1} false).2 (PrOp.proj k) (zeroAlgebra k false) ∧
          IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k)
            (zeroAlgebra k false) := by
    refine ⟨isDiskAlgebraOf_zeroAlgebra k, isSymMonFunctor_zeroAlgebra k false, fun T _ => ?_⟩
    have hp := zeroAlgebra_comp_proj k false
    let m := Mfld2Op.vertex T
    have hR : (subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false) m ≫
        (underlying (Mfld2Op.{w + 1} false).2).ι ≫ zeroAlgebra k false) ≫ PrOp.proj k =
          SSet.const (NFin.pt 1) := by
      simp only [Category.assoc]
      rw [hp, fibre_ι_comp, SSet.comp_const]
    let h := SSet.Subcomplex.lift _ (range_le_fibre _ _ _ hR)
    have hh : h ≫ (underlying (PrOp.proj k)).ι = _ := SSet.Subcomplex.lift_ι _ _
    have hm : (zeroAlgebra k false).app _ m.1 ∈ (underlying (PrOp.proj k)).obj (op ⦋0⦌) :=
      (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun f => f.app (op ⦋0⦌) m.1) hp).trans
        ((vertex_mem_fibre_iff _ _ _).1 m.2))
    refine ⟨h, ⟨_, hm⟩, hh, rfl, (PrOp.extendsFromVertices_fibre 1).isColimitCocone ?_⟩
    rw [← cancel_mono (underlying (PrOp.proj k)).ι, Category.assoc, hh]
    exact (ι₁_cocone_preimage_comp (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false) m
      (zeroAlgebra k false)).trans rfl
  have tensor : IsCocontinuousMultilinear k
      (PrOp.Fam.uncurry₂ (curriedTensor (PrCat.zero.{w} k).carrier)) :=
    fun i _ => by fin_cases i <;> exact PrCat.additive_linear_preservesColimits_zero k _
  have act : IsCocontinuousMultilinear k (PrOp.Fam.uncurry₂
      (MonoidalRightAction.curriedAction (PrCat.zero.{w} k).carrier
        (PrCat.zero.{w} k).carrier).flip) :=
    fun i _ => by fin_cases i <;> exact PrCat.additive_linear_preservesColimits_zero k _
  refine ⟨hfh, ⟨hc, ⟨tensor, act,
    ⟨_, 𝟙 _, ?_, _, 𝟙 _, PrOp.Fam.actionAssocCell _ _ tensor act, ?_, ?_,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    _, 𝟙 _, Groupoid.inv (PrOp.Fam.actionUnitCell _ _ act), ?_, ?_, Category.comp_id _⟩,
    tensor, ?_, ?_⟩, inferInstance⟩ <;>
    exact zeroAlgebra_app_triangle _ _ _ (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ _
      (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> first | rfl | exact PrOp.Fam.Hom.index_proj _ _ _)

end FactorizationHomology

end
