/-
The extension to all families of marked surfaces is symmetric monoidal.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.ExtensionSymMon
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedCoverUniversal

/-!
# The extension to marked surfaces is symmetric monoidal

* `FamPseudoOn.markedExtension_isSymMonFunctor`: when coherent data on families of marked discs
  send fusions to morphisms with universal coordinates, their extension to all families of marked
  surfaces is a symmetric monoidal functor on `Mkd2Op`.
-/

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve DiskFunctor.PathCocone

namespace FamPseudoOn

variable {k : Type w} [Field k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}

/-- Over a cover, the value of the extension has universal coordinates. -/
theorem isUniversalHom_markedExtension (hV : V.HasMarkedProjections) (hF : V.IsMarkedFusing)
    {X Y : coveringClass.{w + 1}.Wide} (F : X ⟶ Y) (hc : IsMarkedCover F.1) :
    IsUniversalHom (((markedExtension hV).val ⟨X, fun _ => trivial⟩ ⟨Y, fun _ => trivial⟩).obj
      ⟨F⟩) := by
  let mX := fun l => extMarked V (X.fam.2 l)
  let mY := fun l => extMarked V (Y.fam.2 l)
  obtain ⟨pX, ⟨iX⟩⟩ := exists_markedPick mX hV
  obtain ⟨pY, ⟨iY⟩⟩ := exists_markedPick mY hV
  let qX := markedExtPick hV X
  let qY := markedExtPick hV Y
  let f := step (V := V) (Large := IsLargeMarked) (fun f h => isLargeSurface_of_hom f.1 h)
    (i := pickIndex (markedExtValue V) (markedExtPick hV) X)
    (j := pickIndex (markedExtValue V) (markedExtPick hV) Y) F
  change IsUniversalHom f.hom
  obtain ⟨hX, hX', ⟨hXi, hXu, ⟨eX⟩⟩, -, -⟩ := Pick.exists_inverse_comparison pX qX
  obtain ⟨hY, hY', ⟨hYi, hYu, ⟨eY⟩⟩, ⟨hYi', hYu', -⟩, ⟨aY⟩⟩ :=
    Pick.exists_inverse_comparison qY pY
  let g := hX ≫ f.hom ≫ hY
  have hg : PrOp.Fam.Hom.index g = OperadicNerve.Fam.Hom.index F.1 := funext fun i => by
    refine (PrOp.Fam.Hom.index_comp hX (f.hom ≫ hY) i).trans ?_
    rw [hXi, Option.bind_some]
    refine (PrOp.Fam.Hom.index_comp f.hom hY i).trans ?_
    rw [hYi, Option.bind_fun_some]
    exact congrFun f.index_hom i
  let e₁ : pX.col.postcomp (PrOp.Fam.Hom.functor g) ≅ pY.col.precomp F :=
    (postcompComp pX.col (PrOp.Fam.Hom.functor hX)
      (PrOp.Fam.Hom.functor f.hom ⋙ PrOp.Fam.Hom.functor hY)).symm ≪≫
    postcompMapIso eX _ ≪≫ (postcompComp qX.col _ _).symm ≪≫ postcompMapIso f.iso _ ≪≫
    (postcompPrecomp qY.col _ _).symm ≪≫ precompMapIso eY _
  have hgu : IsUniversalHom g := isUniversalHom_of_isMarkedCover hV hF mX mY hg
    (postcompMapIso iX.symm _ ≪≫ e₁ ≪≫ precompMapIso iY F) hc
  have hfY : IsUniversalHom (f.hom ≫ hY) := isUniversalHom_of_cancel hXu hgu (𝟙 g)
  refine isUniversalHom_comp hfY hYu' (cellOf
    (Functor.isoWhiskerLeft (PrOp.Fam.Hom.functor f.hom) aY.1) (funext fun i => ?_))
  rw [PrOp.Fam.Hom.index_comp, PrOp.Fam.Hom.index_comp, hYi, hYi', Option.bind_fun_some,
    Option.bind_fun_some]

/-- **The extension to all families of marked surfaces is a symmetric monoidal functor.** -/
theorem markedExtension_isSymMonFunctor (hV : V.HasMarkedProjections) (hF : V.IsMarkedFusing) :
    IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k)
      ((markedExtension hV).toMkd2Map fun _ => trivial) :=
  isSymMonFunctor_toMkd2Map _ fun _ _ F hc => isUniversalHom_markedExtension hV hF F hc

end FamPseudoOn

end FactorizationHomology.Bridge

end
