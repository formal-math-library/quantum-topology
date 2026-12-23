/-
Tuples of readings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.FramedProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.TupleCats

/-!
# Tuples of readings
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

section Hom

variable {X Y : SurfFam.{w}} (α : Fin X.1 → Option (Fin Y.1)) (f : ∀ j, X ⟶ surfSingle (Y.2 j))

variable {α} {f} (hf : ∀ i j, Fam.Hom.index (f j) i = if α i = some j then some 0 else none)

end Hom

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}

namespace Reading

theorem index_read {F G : V.Frame} (r : F ⟶ G) (i : Fin F.card) :
    PrOp.Fam.Hom.index r.read i = OperadicNerve.Fam.Hom.index r.hom i :=
  (congrFun r.iso.2 (some i)).symm.trans (congrFun (Frame.index_val r.hom) i)

variable (ι : V.InertIso) {F G : V.Frame} (α : Fin F.card → Option (Fin G.card))
  (r : ∀ j, F ⟶ G.member j)
  (hr : ∀ i j, OperadicNerve.Fam.Hom.index (r j).hom i = if α i = some j then some 0 else none)

end Reading

end FamPseudo

end FactorizationHomology.Bridge

end
