import Canon.CobordismLow.Framed.CellUnion
import Canon.Lemmas.CobordismLow.Transfer.DisjUnion
import Canon.Lemmas.CobordismLow.Transfer.Equivalent
import Canon.Lemmas.CobordismLow.Transfer.Exists
import Canon.Lemmas.CobordismLow.Transfer.Laws
import Canon.Lemmas.CobordismLow.Transfer.Shape

/-!
# Transfers of 2-cells

Every 2-bordism has a transfer along relabellings of its source and target, and transfers of
equivalent 2-bordisms are equivalent, so transfer is an operation on 2-cells. It respects
identities, vertical composition and disjoint unions, is functorial in the relabellings and
depends only on their maps on the two bordisms.

## Main definitions

* `CobordismLow.FramedTwoCell.transfer r r'`: transfer of 2-cells.
-/

open CategoryTheory Set

noncomputable section

namespace CobordismLow

open FramedBordism (Relabelling)

variable {X X' X'' Y Y' Y'' : FramedPoints} {e g : X.Bijection X'} {e' g' : Y.Bijection Y'}
  {f : X'.Bijection X''} {f' : Y'.Bijection Y''} {M N P : FramedBordism X Y}
  {M' N' P' : FramedBordism X' Y'} {M'' N'' : FramedBordism X'' Y''}

namespace FramedTwoCell

/-- The transfer of a 2-cell along relabellings of its source and its target: the class of a
transfer of a representative, by `transfer_mk` independent of both choices. -/
def transfer (r : Relabelling e e' M M') (r' : Relabelling e e' N N') (x : M ⟶ N) : M' ⟶ N' :=
  mk (Exists.choose (p := FramedTwoBordism.IsTransfer r r' (exists_rep x).choose)
    (FramedTwoBordism.exists_isTransfer r r' _))

/-- Transfer is computed by any transfer of any representative. -/
theorem transfer_mk {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'}
    {S : FramedTwoBordism M N} {T : FramedTwoBordism M' N'}
    (h : FramedTwoBordism.IsTransfer r r' S T) : transfer r r' (mk S) = mk T :=
  mk_eq_mk_iff.2 ((FramedTwoBordism.exists_isTransfer r r' _).choose_spec.isEquivalent h
    (mk_eq_mk_iff.1 (exists_rep (mk S)).choose_spec))

/-- The transfer of an identity is an identity. -/
@[simp]
theorem transfer_id (r : Relabelling e e' M M') : transfer r r (𝟙 M) = 𝟙 M' :=
  transfer_mk (FramedTwoBordism.isTransfer_id r)

/-- Transfer respects vertical composition. -/
theorem transfer_comp (r : Relabelling e e' M M') (r' : Relabelling e e' N N')
    (r'' : Relabelling e e' P P') (x : M ⟶ N) (y : N ⟶ P) :
    transfer r r'' (x ≫ y) = transfer r r' x ≫ transfer r' r'' y := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨S₂, rfl⟩ := exists_rep y
  obtain ⟨T, hT⟩ := FramedTwoBordism.exists_isTransfer r r' S
  obtain ⟨T₂, hT₂⟩ := FramedTwoBordism.exists_isTransfer r' r'' S₂
  obtain ⟨U, U', hU, hU', hUT⟩ := hT.exists_vcomp hT₂
  rw [transfer_mk hT, transfer_mk hT₂]
  change transfer r r'' ((mk S).vcomp (mk S₂)) = (mk T).vcomp (mk T₂)
  rw [vcomp_mk hU, vcomp_mk hU', transfer_mk hUT]

/-- Transfer along identities changes nothing. -/
@[simp]
theorem transfer_refl (x : M ⟶ N) :
    transfer (Relabelling.refl M) (Relabelling.refl N) x = x := by
  obtain ⟨S, rfl⟩ := exists_rep x
  exact transfer_mk (.refl S)

/-- Transfer depends only on the maps of the relabellings on the two bordisms. -/
theorem transfer_congr {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'}
    {s : Relabelling g g' M M'} {s' : Relabelling g g' N N'}
    (h : EqOn r.toFun s.toFun M.toSurface.carrier)
    (h' : EqOn r'.toFun s'.toFun N.toSurface.carrier) (x : M ⟶ N) :
    transfer r r' x = transfer s s' x := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨T, hT⟩ := FramedTwoBordism.exists_isTransfer r r' S
  rw [transfer_mk hT, transfer_mk (hT.congr h h')]

/-- Transfer along composites is composite transfer. -/
theorem transfer_trans (r : Relabelling e e' M M') (r' : Relabelling e e' N N')
    (s : Relabelling f f' M' M'') (s' : Relabelling f f' N' N'') (x : M ⟶ N) :
    transfer (r.trans s) (r'.trans s') x = transfer s s' (transfer r r' x) := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨T, hT⟩ := FramedTwoBordism.exists_isTransfer r r' S
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isTransfer s s' T
  rw [transfer_mk (hT.trans hU), transfer_mk hT, transfer_mk hU]

/-- The transfer of the isomorphism of two bordisms with one surface is the isomorphism of the
relabelled bordisms. -/
theorem transfer_shapeIso (r : Relabelling e e' M M') (r' : Relabelling e e' N N')
    (h : M.toSurface = N.toSurface) (h' : M'.toSurface = N'.toSurface)
    (he : EqOn r.toFun r'.toFun M.toSurface.carrier) :
    transfer r r' (shapeIso M N h).hom = (shapeIso M' N' h').hom :=
  transfer_mk (FramedTwoBordism.isTransfer_shape r r' h h' he)

/-- Transfer respects disjoint unions. -/
theorem transfer_disjUnion {Z Z' W W' : FramedPoints} {c : Z.Bijection Z'} {d : W.Bijection W'}
    {A B : FramedBordism Z W} {A' B' : FramedBordism Z' W'} (r : Relabelling e e' M M')
    (r' : Relabelling e e' N N') (s : Relabelling c d A A') (s' : Relabelling c d B B')
    (x : M ⟶ N) (y : A ⟶ B) :
    transfer (r.disjUnion s) (r'.disjUnion s') (disjUnion x y) =
      disjUnion (transfer r r' x) (transfer s s' y) := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨U, rfl⟩ := exists_rep y
  obtain ⟨T, hT⟩ := FramedTwoBordism.exists_isTransfer r r' S
  obtain ⟨V, hV⟩ := FramedTwoBordism.exists_isTransfer s s' U
  rw [transfer_mk hT, transfer_mk hV, disjUnion_mk, disjUnion_mk, transfer_mk (hT.disjUnion hV)]

end FramedTwoCell

end CobordismLow
