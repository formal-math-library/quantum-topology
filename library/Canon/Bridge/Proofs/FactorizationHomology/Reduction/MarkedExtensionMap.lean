/-
The map of the extension to all marked surfaces on the marked discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPick

/-!
# The extension on marked discs

* `FamPseudoOn.markedExtension_toMap`: on families of marked discs the extension gives the map of
  the data.
* `FamPseudoOn.ι_toMkd2Map_markedExtension`: the map of the extension on `Mkd2Op` restricts to
  that of the data on `Disk2MkdOp`.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}

/-- On families of marked discs the extension gives the map of the data. -/
theorem markedExtension_toMap (hV : V.HasMarkedProjections) {K : SSet.{w + 2}}
    (j : K ⟶ OperadicNerve MarkedPointSurface.forget.{w + 1}
      MarkedPointSurface.continuous_comp.{w + 1})
    (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
      ((OperadicNerve.family (j.app _ v)).2 l).IsDiskUnion)
    (hjE : ∀ e : K _⦋1⦌, coveringClass.mem ((CoherentNerve.underlying (j.app _ e)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))) :
    (markedExtension hV).toMap j (fun _ _ => trivial) hjE = V.toMap j hj hjE :=
  assemble_toMap (fun {M N : MarkedPointSurface.{w + 1}} (f : M ⟶ N) h => isLargeSurface_of_hom f.1 h)
    (markedExtValue V) (markedExtPick hV)
    (fun h => not_isLargeMarked_of_isDiskUnion h) (pickIndex_markedExtPick hV) j hj hjE

/-- The map of the extension restricts to that of the data on marked discs. -/
theorem ι_toMkd2Map_markedExtension (hV : V.HasMarkedProjections) :
    (Disk2MkdOp.{w + 1}).ι ≫ (markedExtension hV).toMkd2Map (fun _ => trivial) =
      V.toDisk2MkdMap fun _ h => h :=
  Eq.trans (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
    (markedExtension_toMap hV ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.coveringSubcomplex.ι)
      (fun v l => (vertex_mem_fullSubcomplex_iff _).1 v.2 l)
      (fun e => coveringClass_mem_edge e.1))

end FamPseudoOn

end FactorizationHomology.Bridge

end
