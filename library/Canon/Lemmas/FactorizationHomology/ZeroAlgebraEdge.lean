/-
The zero algebra on the edge of a morphism of families of surfaces.
-/
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveMember
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.PrOperad.Simplices

/-!
# The zero algebra on edges

* `FactorizationHomology.zeroAlgebra_app_edge`: the zero algebra sends the edge of a morphism of
  families of surfaces to the edge of the morphism with the same index map.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace FactorizationHomology

open PrTensor

variable {k : Type w} [CommRing k]

variable (k) in
/-- The zero algebra sends the edge of a morphism of families of surfaces to the edge of any
morphism between the families of copies of the zero category with the same index map. -/
theorem zeroAlgebra_app_edge (s : Bool)
    {X Y : OperadicNerve.Fam (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s)}
    (f : X ⟶ Y) (g : PrOp.zeroFam.{w} k X.1 ⟶ PrOp.zeroFam.{w} k Y.1)
    (hg : PrOp.Fam.Hom.index g = OperadicNerve.Fam.Hom.index f) :
    (zeroAlgebra k s).app _ (OperadicNerve.edge f) = PrOp.edge g := by
  change (zeroAlgebra k s).app _
    ((Mfld2Op.ofNerve s).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = _
  have h := Mfld2Op.proj_ofNerve s (op ⦋1⦌) (ComposableArrows.mk₁ f)
  change (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌)
    (((Mfld2Op.{w + 1} s).2.app (op ⦋1⦌) _ : ComposableArrows FinPtd.{w + 2} 1) ⋙
      PrOp.zeroFunctor k) = _
  rw [h]
  change (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌)
    ((ComposableArrows.mk₁ _ ⋙ OperadicNerve.Fam.indexFunctor _ _) ⋙ PrOp.zeroFunctor k) = _
  rw [CoherentNerve.mk₁_comp, CoherentNerve.mk₁_comp]
  refine congrArg (fun f' : PrOp.zeroFam.{w} k X.1 ⟶ PrOp.zeroFam.{w} k Y.1 =>
    (CoherentNerve.ofNerve (PrOp.Fam.{w} k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f')) ?_
  exact PrOp.zeroFam_hom_ext k (Eq.trans (funext fun i => rfl) hg.symm)

end FactorizationHomology
