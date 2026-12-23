/-
The class of the covering morphisms of families of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Restricted
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Covering

/-!
# Maps out of the marked surfaces from coherent data on covering morphisms

* `FactorizationHomology.Bridge.coveringClass`: the covering morphisms as a class closed under
  composition and paths.
* `FamPseudoOn.toMkd2Map`, `FamPseudoOn.toDisk2MkdMap`: the maps on `Mkd2Op` and on its marked
  discs of coherent data on covering morphisms.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

open MarkedPointSurface

/-- The covering morphisms of families of marked surfaces. -/
def coveringClass : FamClass MarkedPointSurface.forget.{u} MarkedPointSurface.continuous_comp.{u}
    where
  mem F := CoversMarks F
  mem_id := coversMarks_id
  mem_comp := coversMarks_comp_of
  mem_path := coversMarks_of_joined

/-- The edges of `Mkd2Op` are in the class. -/
theorem coveringClass_mem_edge (e : (Mkd2Op.{u}).1 _⦋1⦌) :
    coveringClass.mem ((CoherentNerve.underlying e.1).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) := by
  have h := e.2 (𝟙 ⦋1⦌)
  rwa [op_id, Functor.map_id_apply] at h

namespace FamPseudoOn

variable {k : Type w} [CommRing k] {P : MarkedPointSurface.{w + 1} → Prop}
  (V : FamPseudoOn k coveringClass.{w + 1} P)

/-- The map on marked surfaces of data on all of them. -/
def toMkd2Map (hP : ∀ M, P M) : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k :=
  V.toMap Mkd2Op.coveringSubcomplex.ι (fun _ _ => hP _) coveringClass_mem_edge

theorem toMkd2Map_proj (hP : ∀ M, P M) :
    V.toMkd2Map hP ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2 :=
  V.toMap_proj _ _ _

/-- The map on marked discs of data on them. -/
def toDisk2MkdMap (hP : ∀ M : MarkedPointSurface.{w + 1}, M.IsDiskUnion → P M) :
    (Disk2MkdOp.{w + 1} : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k :=
  V.toMap ((Disk2MkdOp.{w + 1}).ι ≫ Mkd2Op.coveringSubcomplex.ι)
    (fun v l => hP _ ((vertex_mem_fullSubcomplex_iff _).1 v.2 l))
    (fun e => coveringClass_mem_edge e.1)

end FamPseudoOn

end FactorizationHomology.Bridge

end
