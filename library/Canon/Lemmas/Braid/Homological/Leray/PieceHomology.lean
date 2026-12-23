import Canon.Lemmas.Braid.Homological.Leray.Pieces
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# The homology of the pieces of the Lawrence–Krammer cover

Every piece `Braid.Leray.piece p κ κ'` of the cover is a disjoint union of contractible sheets,
named by `Braid.Leray.label`.  Hence a piece has no singular homology in positive degrees, and
its homology of degree `0` is the free abelian group on the names of its sheets; a continuous
map between pieces that carries sheets into sheets acts on these groups through the map of
names.

## Main definitions and results

* `Braid.Leray.pieceLabel`: the name of the sheet of a point of a piece, as a continuous map to
  the discrete space of the names that occur.
* `Braid.Leray.subsingleton_pieceHomology`: a piece has no homology in positive degrees.
* `Braid.Leray.pieceEquiv`: the homology of degree `0` of a piece is the free abelian group on
  the names of its sheets; `Braid.Leray.pieceEquiv_map`: naturality.
-/

namespace Braid

namespace Leray

open AlgebraicTopology SingularHomology

variable {n : ℕ} (p : Fin n → ℝ)

/-- The name of the sheet of a point of a piece, among the names that occur. -/
noncomputable def pieceLabel (κ κ' : Kind) (z : piece p κ κ') : {j : Sheet n // IsLabel κ κ' j} :=
  ⟨label p κ κ' z, isLabel_label p κ κ' z⟩

variable {p}

/-- For punctures in increasing order and two kinds that each ask for a half plane or for a strip,
the name of the sheet is a continuous function on the piece. -/
theorem continuous_pieceLabel (hp : StrictMono p) {κ κ' : Kind} (hκ : κ.1 = true ∨ κ.2 = true)
    (hκ' : κ'.1 = true ∨ κ'.2 = true) : Continuous (pieceLabel p κ κ') :=
  (continuousOn_iff_continuous_domRestrict.1 (continuousOn_label p hp hκ hκ')).subtype_mk _

/-- The sheets of a piece, as fibres of the name map, are contractible. -/
theorem contractibleSpace_pieceLabel_fibre (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1)
    {κ κ' : Kind} (hκ : κ.1 = true ∨ κ.2 = true) (hκ' : κ'.1 = true ∨ κ'.2 = true)
    (j : {j : Sheet n // IsLabel κ κ' j}) : ContractibleSpace (pieceLabel p κ κ' ⁻¹' {j}) := by
  have := contractibleSpace_label_fibre p hp hp1 hκ hκ' j.2
  let e : (pieceLabel p κ κ' ⁻¹' {j}) ≃ₜ
      ↥{z : OrdCover p | z ∈ piece p κ κ' ∧ label p κ κ' z = j.1} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, congrArg Subtype.val z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, Subtype.ext z.2.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.contractibleSpace

/-- A piece of the cover has no singular homology in positive degrees. -/
theorem subsingleton_pieceHomology (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1) {κ κ' : Kind}
    (hκ : κ.1 = true ∨ κ.2 = true) (hκ' : κ'.1 = true ∨ κ'.2 = true) {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (subspaceHomology (ModuleCat.of ℤ ℤ) (piece p κ κ') k) :=
  subsingleton_singularHomology_of_contractibleSpace_fibres (ModuleCat.of ℤ ℤ)
    (continuous_pieceLabel hp hκ hκ') (contractibleSpace_pieceLabel_fibre hp hp1 hκ hκ') hk

/-- The homology of degree `0` of a piece of the cover is the free abelian group on the names
of its sheets. -/
noncomputable def pieceEquiv (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1) {κ κ' : Kind}
    (hκ : κ.1 = true ∨ κ.2 = true) (hκ' : κ'.1 = true ∨ κ'.2 = true) :
    subspaceHomology (ModuleCat.of ℤ ℤ) (piece p κ κ') 0 ≃ₗ[ℤ]
      ({j : Sheet n // IsLabel κ κ' j} →₀ ℤ) :=
  sheetEquiv (ModuleCat.of ℤ ℤ) (pieceLabel p κ κ') (continuous_pieceLabel hp hκ hκ') fun j => by
    have := contractibleSpace_pieceLabel_fibre hp hp1 hκ hκ' j
    infer_instance

/-- Naturality of `pieceEquiv`: a continuous self-map of the cover that maps a piece into a
piece and sheets into sheets acts on the homology of degree `0` through the map of names. -/
theorem pieceEquiv_map (hp : StrictMono p) (hp1 : ∀ j, |p j| < 1) {κ₁ κ₁' κ₂ κ₂' : Kind}
    (h₁ : κ₁.1 = true ∨ κ₁.2 = true) (h₁' : κ₁'.1 = true ∨ κ₁'.2 = true)
    (h₂ : κ₂.1 = true ∨ κ₂.2 = true) (h₂' : κ₂'.1 = true ∨ κ₂'.2 = true)
    (f : C(OrdCover p, OrdCover p)) (hf : Set.MapsTo f (piece p κ₁ κ₁') (piece p κ₂ κ₂'))
    (φ : {j : Sheet n // IsLabel κ₁ κ₁' j} → {j : Sheet n // IsLabel κ₂ κ₂' j})
    (hφ : ∀ z ∈ piece p κ₁ κ₁', label p κ₂ κ₂' (f z) = (φ ⟨label p κ₁ κ₁' z,
      isLabel_label p κ₁ κ₁' z⟩ : Sheet n))
    (x : subspaceHomology (ModuleCat.of ℤ ℤ) (piece p κ₁ κ₁') 0) :
    pieceEquiv hp hp1 h₂ h₂' (subspaceHomologyMap (ModuleCat.of ℤ ℤ) f hf 0 x) =
      Finsupp.mapDomain φ (pieceEquiv hp hp1 h₁ h₁' x) :=
  sheetEquiv_map (ModuleCat.of ℤ ℤ) (pieceLabel p κ₁ κ₁') _ _ (pieceLabel p κ₂ κ₂') _ _
    (restrictPair f hf) φ (fun z => Subtype.ext (hφ z.1 z.2)) x

end Leray

end Braid
