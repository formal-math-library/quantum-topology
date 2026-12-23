/-
Functors out of the value at a surface beside the marked plane, seen on first-marked families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DeterminesNatural
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedBesideFusion
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedWriteFactor

/-!
# Detection on first-marked families

The value at the marked plane beside a surface is the product of the two values.  Functors of
several variables out of it are determined on the first-marked families over the pair, as soon as,
with the first argument fixed, they are determined on the unions of discs of the surface.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor PrTensor PrTensor.PrOp.Fam MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {T : Pr.{w, w, w + 1} k}

variable (h𝔾 : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)

variable {hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f}
  {S : Surface.{w + 1} false}

/-- The cocone of the value at a surface on its unions of discs. -/
abbrev surfaceTaut (S : Surface.{w + 1} false) :
    (surfaceReading 𝔾).PathCocone S ((markedReading 𝔾).obj ⟨unmarkedOne.obj S, trivial⟩) :=
  PathCocone.comap unmarkedOne continuous_unmarkedOne (fun _ _ => trivial)
    ((markedReading 𝔾).tautCocone ⟨unmarkedOne.obj S, trivial⟩)

variable {Φ Φ' : (markedReading 𝔾).obj ⟨besideMarked.obj S, trivial⟩ ⥤
  (PrOp.Fam.single T).total}

end FactorizationHomology.Bridge

end
