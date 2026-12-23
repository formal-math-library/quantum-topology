import Canon.CobordismLow.Framed.Arcs

/-!
# Arcs over bijections of framed points

The sheet of the source is relabelled onto the arcs over a bijection of framed points.

## Main definitions

* `CobordismLow.FramedBordism.Relabelling.arcs e`: the relabelling of the sheet onto the arcs.
-/

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedBordism

variable {X X' : FramedPoints}

/-- Two bordisms onto which one cylinder is relabelled by the same positions are equal. -/
theorem Relabelling.eq_of_pos_eq {Y Y' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
    {M : FramedBordism X Y} {N N' : FramedBordism X' Y'} (r : Relabelling e e' M N)
    (r' : Relabelling e e' M N') (h : r.pos = r'.pos) : N = N' := by
  refine FramedBordism.ext (r.length_eq.symm.trans r'.length_eq)
    (eq_of_isFramedMap r.isFramedMap (h ▸ r'.isFramedMap)
      (fun q hq ↦ ⟨_, r.isFramedMap_inv.mapsTo hq, r.right_inv hq⟩) fun q hq ↦ ?_)
  rw [h]
  exact ⟨_, r'.isFramedMap_inv.mapsTo hq, r'.right_inv hq⟩

/-- The relabelling of the sheet onto the arcs over a bijection. -/
def Relabelling.arcs (e : X.Bijection X') :
    Relabelling (FramedPoints.Bijection.refl X) e (cylinder X 1 zero_le_one) (arcs e) :=
  (exists_arcs e).choose_spec.choose

/-- The positions of the relabelling onto the arcs. -/
theorem Relabelling.pos_arcs (e : X.Bijection X') :
    (Relabelling.arcs e).pos = arcsPos e.toFun :=
  (exists_arcs e).choose_spec.choose_spec

/-- The arcs have length one. -/
@[simp]
theorem length_arcs (e : X.Bijection X') : (arcs e).length = 1 :=
  ((Relabelling.arcs e).length_eq).symm

/-- The choice in the definition of the arcs is harmless: they are the only bordism onto which
the cylinder is relabelled by their positions. -/
theorem arcs_unique (e : X.Bijection X') {M : FramedBordism X X'}
    (r : Relabelling (FramedPoints.Bijection.refl X) e (cylinder X 1 zero_le_one) M)
    (h : r.pos = arcsPos e.toFun) : M = arcs e :=
  r.eq_of_pos_eq (Relabelling.arcs e) (h.trans (Relabelling.pos_arcs e).symm)

end FramedBordism

end CobordismLow
