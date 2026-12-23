/-
Monoidal homomorphism and transformation data on the identity of the connected symmetric monoidal
bicategory of integers, with constant cells.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.Lemmas.Bicategory.ConnectedIntegerModel

/-!
# Homomorphism data on the connected bicategory of integers

On the identity homomorphism of the model of `Canon.Lemmas.Bicategory.ConnectedIntegerModel`,
with the comparison `kχ`, every choice of constant values for the cells `ω`, `γ`, `δ`, `u` gives
(braided) monoidal homomorphism data, and every choice of constant values for `Π` and `M` gives
monoidal transformation data on the identity transformation: the laws of the modifications say
that the values do not change along 1-cells, and every two objects of the model are joined by a
1-cell.

* `ConnectedIntegerModel.kHom w g d`: the monoidal homomorphism data with `ω = w`, `γ = g`,
  `δ = d`.
* `ConnectedIntegerModel.kBraided w g d v`: the braided monoidal homomorphism data with `u = v`.
* `ConnectedIntegerModel.kTransData w g d w' g' d' q e`: the monoidal transformation data with
  `Π = q`, `M = e`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ConnectedIntegerModel

/-- Monoidal homomorphism data on the identity of the model, with the comparison `kχ`, the
identity unit comparison and the constant cells `ω = w`, `γ = g`, `δ = d`. -/
def kHom (w g d : ℤ) : MonoidalHomomorphismData kU kU where
  toPseudofunctor := Pseudofunctor.id KObj
  χ := kχ
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := isoOfInt rfl w
  ω_naturality _ _ _ := hom₂_ext ((val_comp_left_eq (val_whiskerLeft_eq _ (val_isoOfInt _ w))
      (val_pasteNat_zero (val_assocNat _ _ _) (val_pasteNat_zero
        (val_tensorNat_zero (val_idNat _) (val_kχ_naturality _)) (val_kχ_naturality _)))).trans
    (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (val_kχ_naturality _) (val_idNat _))
        (val_pasteNat_zero (val_kχ_naturality _) (val_mapSquare_id_zero (val_assocNat _ _ _))))
      (val_whiskerRight_eq (val_isoOfInt _ w) _)).symm)
  γ _ := isoOfInt rfl g
  γ_naturality _ := hom₂_ext ((val_comp_left_eq (val_whiskerLeft_eq _ (val_isoOfInt _ g))
      (val_pasteNat_zero (val_tensorNat_zero rfl (val_idNat _))
        (val_pasteNat_zero (val_kχ_naturality _) (val_mapSquare_id_zero (val_lNat _))))).trans
    (val_comp_right_eq (val_lNat _) (val_whiskerRight_eq (val_isoOfInt _ g) _)).symm)
  δ _ := isoOfInt rfl d
  δ_naturality _ := hom₂_ext ((val_comp_left_eq (val_whiskerLeft_eq _ (val_isoOfInt _ d))
      (val_rNat _)).trans
    (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero (val_idNat _) rfl)
        (val_pasteNat_zero (val_kχ_naturality _) (val_mapSquare_id_zero (val_rNat _))))
      (val_whiskerRight_eq (val_isoOfInt _ d) _)).symm)

/-- Braided monoidal homomorphism data on `kHom w g d`, with the constant cell `u = v`. -/
def kBraided (w g d v : ℤ) :
    BraidedMonoidalHomomorphismData kSm.toBraidedMonoidalBicategory
      kSm.toBraidedMonoidalBicategory where
  toMonoidalHomomorphismData := kHom w g d
  u _ _ := isoOfInt rfl v
  u_naturality _ _ := hom₂_ext ((val_comp_left_eq (val_whiskerLeft_eq _ (val_isoOfInt _ v))
      (val_pasteNat_zero (val_kχ_naturality _) (val_mapSquare_id_zero (val_bNat _ _)))).trans
    (val_comp_right_eq (val_pasteNat_zero (val_bNat _ _) (val_kχ_naturality _))
      (val_whiskerRight_eq (val_isoOfInt _ v) _)).symm)

/-- Monoidal transformation data on the identity transformation, from `kHom w g d` to
`kHom w' g' d'`, with the constant cells `Π = q` and `M = e`. -/
def kTransData (w g d w' g' d' q e : ℤ) :
    MonoidalTransformationData (kHom w g d) (kHom w' g' d') where
  toStrongTrans := Pseudofunctor.StrongTrans.id _
  tensorMod _ _ := isoOfInt rfl q
  tensorMod_naturality _ _ := hom₂_ext ((val_comp_left_eq (val_whiskerLeft_eq _ (val_isoOfInt _ q))
      (val_pasteNat_zero (val_kχ_naturality _) rfl)).trans
    (val_comp_right_eq (val_pasteNat_zero (val_tensorNat_zero rfl rfl) (val_kχ_naturality _))
      (val_whiskerRight_eq (val_isoOfInt _ q) _)).symm)
  unitMod := isoOfInt rfl e

end CategoryTheory.Bicategory.ConnectedIntegerModel
