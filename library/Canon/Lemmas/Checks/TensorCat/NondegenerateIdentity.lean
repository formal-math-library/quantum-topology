/-
The identity bimodule of a braided fusion category is closed exactly for non-degenerate ones.
-/
import Canon.Lemmas.TensorCat.IdentityClosed
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare

/-!
# Non-degeneracy by the identity bimodule

Kong and Zheng call a braided fusion category `B` non-degenerate when its monoidal `B`–`B`-bimodule
`B` is closed, and refer to Drinfeld, Gelaki, Nikshych and Ostrik for equivalent conditions.

* `Checks.isClosed_identity_iff_hasTrivialMugerCenter`: the identity bimodule is closed if and only
  if every transparent object is a sum of copies of the unit object.
* `Checks.isClosed_identity_iff_isNondegenerate`: the same with the matrix `S̃` of the double
  braidings of simple objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace Checks

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  (B : LinearMonoidalCat.{w, v, max u v} k) [BraidedCategory B.carrier] [IsFusion k B.carrier]
  [∀ X : B.carrier, PreservesFiniteColimits (tensorLeft X)]

/-- The identity bimodule of a braided fusion category is closed if and only if the category has
trivial Müger centre. The tensor product of a fusion category is right exact
(`TensorCat.preservesFiniteColimits_tensorLeft_of_isFusion`), as the identity bimodule asks. -/
theorem isClosed_identity_iff_hasTrivialMugerCenter :
    (CentralBimodule.identity B).IsClosed ↔ HasTrivialMugerCenter B.carrier := by
  have : IsSemisimple B.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : Simple (𝟙_ B.carrier) := simple_unit_of_isSemisimple k
  have : HasKernels B.carrier := IsLocallyFinite.hasKernels k B.carrier
  constructor
  · intro hP
    refine (hasTrivialMugerCenter_iff_forall_simple k).2 fun X hX hT => ?_
    by_contra hno
    obtain ⟨e⟩ := DrinfeldCenter.nonempty_iso_of_mugerCenter hT
    have h0 : Subsingleton (X ⟶ 𝟙_ B.carrier) := subsingleton_of_forall_eq 0 fun f => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hno ⟨asIso f⟩
    rcases IsDeligneProduct.id_eq_zero_of_iso
      (IsDeligneTensorProduct.isDeligneProduct hP) (Or.inl h0)
      (tensorObjUnitIso (DrinfeldCenter.ofBraided B.carrier)
          ((DrinfeldCenter.ofReverseBraided B.carrier).obj X) ≪≫ e.symm ≪≫
        (objUnitTensorIso (DrinfeldCenter.ofReverseBraided B.carrier)
          ((DrinfeldCenter.ofBraided B.carrier).obj X)).symm) with h | h
    · exact id_nonzero X h
    · exact id_nonzero (𝟙_ B.carrier) h
  · intro hM
    have hT : IsDeligneProduct k (CentralBimodule.identity B).functor :=
      DrinfeldCenter.isDeligneProduct_revTensor_of_hasTrivialMugerCenter hM
    let _ := (CentralBimodule.identity B).monoidal
    have hZ : IsFusion k (DrinfeldCenter B.carrier) :=
      DrinfeldCenter.isFusion_of_isFusion_of_charZero k
    have : IsLocallyFinite k (DrinfeldCenter (CentralBimodule.identity B).carrier) :=
      hZ.toIsLocallyFinite
    have : IsSemisimple (DrinfeldCenter (CentralBimodule.identity B).carrier) :=
      IsMultifusion.toIsSemisimple (k := k) (C := DrinfeldCenter B.carrier)
    exact hT.isDeligneTensorProduct

/-- The identity bimodule of a braided fusion category is closed if and only if the matrix `S̃` of
the category is non-degenerate. -/
theorem isClosed_identity_iff_isNondegenerate :
    (CentralBimodule.identity B).IsClosed ↔ TensorCat.IsNondegenerate k B.carrier :=
  (isClosed_identity_iff_hasTrivialMugerCenter B).trans
    (isNondegenerate_iff_hasTrivialMugerCenter k).symm

end Checks
