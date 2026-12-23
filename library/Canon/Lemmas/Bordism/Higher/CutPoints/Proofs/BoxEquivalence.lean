import Canon.CobordismLurie.FibrewiseBounded.Proofs.Weighted
import Canon.Lemmas.Bordism.Higher.CutPoints.PBordMove
import Canon.Lemmas.Bordism.Higher.CutPoints.Retract
import Canon.Lemmas.Bordism.Higher.CutPoints.WideMove

/-!
# Framed bordisms with cut points and framed bordisms in boxes

Cutting the closed framed manifolds of width one down to the boxes about their cut points is a weak
equivalence onto the framed bordisms in the model of Calaque and Scheimbauer, at every level.  The
inverse bends the whole line into the box; moving the bending back to the identity gives the two
homotopies.  The same holds for manifolds with boundary and bordisms with boundary theory.

## Main results

* `HigherBord.wideBord.isWeakEquivalence_toPBord`: the case of closed manifolds.
* `HigherBord.wideBdryBord.isWeakEquivalence_toPBord`: the case of manifolds with boundary.
-/

open CategoryTheory

namespace HigherBord

noncomputable section

variable {n d : ℕ} (M : HigherCat.SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ)

/-- **Framed bordisms of width one are the framed bordisms in boxes**, at every level up to weak
equivalence. -/
theorem wideBord.isWeakEquivalence_toPBord :
    HigherCat.IsWeakEquivalence (((wideBord.toPBord n d one_pos).app M).app K) :=
  CobordismLurie.Compression.isWeakEquivalence_of_weighted _
    { app := fun _ => TypeCat.ofHom fun q =>
        ⟨CutData.ofBox q.1.1 q.1.2, q.isClosed_ofBox, q.isWide_ofBox⟩
      naturality := fun _ _ f => by
        ext q : 3
        exact Subtype.ext (CutData.ofBox_spatial f.unop.toOrderHom q.1.1 q.1.2).symm }
    (fun _ p w => ⟨p.1.spread w, p.2.1.spread w, p.2.2.spread w⟩)
    (fun f _ _ => Subtype.ext (CutData.spatial_spread f.unop.toOrderHom))
    (fun _ _ => Subtype.ext CutData.spread_zero)
    (fun _ p => Subtype.ext p.1.ofBox_toBox.symm)
    (fun _ q w => q.spread w)
    (fun f q w => q.spatial_spread f.unop.toOrderHom w)
    (fun _ q => q.spread_zero)
    (fun _ q => Subtype.ext (CutData.toBox_ofBox q.1.1 q.1.2).symm)

/-- **Framed bordisms with boundary theory, of width one, are those in boxes**, at every level up to
weak equivalence. -/
theorem wideBdryBord.isWeakEquivalence_toPBord :
    HigherCat.IsWeakEquivalence (((wideBdryBord.toPBord n d one_pos).app M).app K) :=
  CobordismLurie.Compression.isWeakEquivalence_of_weighted _
    { app := fun _ => TypeCat.ofHom fun q =>
        ⟨CutData.ofBox q.1.1.1 q.1.1.2, q.hasWideBoundary_ofBox⟩
      naturality := fun _ _ f => by
        ext q : 3
        exact Subtype.ext (CutData.ofBox_spatial f.unop.toOrderHom q.1.1.1 q.1.1.2).symm }
    (fun _ p w => ⟨p.1.spread w, p.2.spread w⟩)
    (fun f _ _ => Subtype.ext (CutData.spatial_spread f.unop.toOrderHom))
    (fun _ _ => Subtype.ext CutData.spread_zero)
    (fun _ p => Subtype.ext p.1.ofBox_toBox.symm)
    (fun _ q w => q.spread w)
    (fun f q w => q.spatial_spread f.unop.toOrderHom w)
    (fun _ q => q.spread_zero)
    (fun _ q => Subtype.ext (Subtype.ext (CutData.toBox_ofBox q.1.1.1 q.1.1.2).symm))

end

end HigherBord
