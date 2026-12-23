/-
The regular representation inside a modular category.
-/
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.GradedExtensionEquivalence
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.QuantumInvariant.Dichromatic.DoubleTwist

/-!
# Representations of a finite group inside a modular category

Bärenz and Barrett include the representations of a finite group `G`, with the trivial braiding
and the trivial twist, into a modular category and evaluate the invariant of the inclusion with the
regular representation, which is the sum of the irreducible representations `ρ`, each taken as
often as its quantum dimension says.  This file proves, for `Dichromatic.IsRepInclusion`, that the
quantum dimensions and the traces of the double braidings in the modular category are the ones of
vector spaces, and that the image of the regular representation has this decomposition.

## Main statements

* `ChecksRepInclusion.ribbonScalarDim_obj`: the quantum dimension of the image of a representation
  is its dimension.
* `ChecksRepInclusion.endScalar_sPairing_obj`: the trace of the double braiding of two images is
  the product of the dimensions.
* `ChecksRepInclusion.finrank_regular_hom_of_essImage`, `ChecksRepInclusion.regular_hom_eq_zero`:
  the multiplicity of a simple object in the image of the regular representation is its
  quantum dimension if it comes from a representation, and zero otherwise.
-/

universe u v' u'

namespace ChecksRepInclusion

open CategoryTheory MonoidalCategory TensorCat Dichromatic Module

variable {k : Type u} [Field k] {G : Type u} [Group G] {D : Type u'} [Category.{v'} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 D ≅ 𝟭 D} {F : FDRep k G ⥤ D} [F.Monoidal]

/-- The quantum dimension, in the modular category, of the image of a representation is the
dimension of its vector space. -/
theorem ribbonScalarDim_obj (h : IsRepInclusion θ F) (X : FDRep k G) :
    ribbonScalarDim k θ (F.obj X) = (finrank k X : k) := by
  have := h.additive
  have := h.linear
  have := h.faithful
  let _ : F.Braided := { braided := h.map_braiding }
  rw [← fdRep_ribbonScalarDim_refl k G X]
  exact ribbonScalarDim_map k F (θ := Iso.refl _) (fun Y => by
    rw [h.twist_obj Y]; exact F.map_id Y) X

/-- The trace of the double braiding of the images of two representations is the product of their
dimensions. -/
theorem endScalar_sPairing_obj (h : IsRepInclusion θ F) (X Y : FDRep k G) :
    endScalar k (sPairing θ (F.obj X) (F.obj Y)) = (finrank k X : k) * finrank k Y := by
  have := h.additive
  have := h.linear
  have := h.faithful
  let _ : F.Braided := { braided := h.map_braiding }
  rw [endScalar_sPairing_map k F (θ := Iso.refl _) (fun Z => by
    rw [h.twist_obj Z]; exact F.map_id Z) X Y,
    endScalar_sPairing_refl_of_symmetric k (fdRep_unit_end_bijective k G)]
  exact congrArg₂ (· * ·) (fdRep_ribbonScalarDim_refl k G X) (fdRep_ribbonScalarDim_refl k G Y)

/-- A simple object of the modular category that receives a nonzero morphism from the image of a
representation is itself the image of a representation. -/
theorem essImage_of_hom_ne_zero (h : IsRepInclusion θ F) {X : FDRep k G} {Z : D} [Simple Z]
    (f : F.obj X ⟶ Z) (hf : f ≠ 0) : F.essImage Z := by
  have := h.additive
  have := h.full
  have := h.faithful
  have hD : IsFusion k D := h.isModular.1.1
  have hepi : Epi f := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
    subst ha
    exact epi_of_nonzero_to_simple hf
  have := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k f
  have := Abelian.hasFiniteBiproducts (C := FDRep k G)
  exact essImage_of_sum_eq_id F (fun _ : Fin 1 => X) (fun _ => section_ f) (fun _ => f)
    (by simp)

variable [Finite G]

/-- A simple object of the modular category that comes from a representation occurs in the image of
the regular representation as often as its quantum dimension says. -/
theorem finrank_regular_hom_of_essImage (h : IsRepInclusion θ F) {Z : D} (hZ : F.essImage Z) :
    (finrank k (F.obj (FDRep.of (Representation.leftRegular k G)) ⟶ Z) : k) =
      ribbonScalarDim k θ Z := by
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  obtain ⟨X, ⟨e⟩⟩ := hZ
  let R : FDRep k G := FDRep.of (Representation.leftRegular k G)
  let φ : (R ⟶ X) ≃ₗ[k] (F.obj R ⟶ F.obj X) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
  rw [← ribbonScalarDim_eq_of_iso k θ e, ribbonScalarDim_obj h, ← fdRep_finrank_regular_hom X]
  exact congrArg Nat.cast (φ.trans (Linear.homCongr k (Iso.refl _) e)).finrank_eq.symm

/-- A simple object of the modular category that does not come from a representation does not occur
in the image of the regular representation. -/
theorem regular_hom_eq_zero (h : IsRepInclusion θ F) {Z : D} [Simple Z] (hZ : ¬ F.essImage Z)
    (f : F.obj (FDRep.of (Representation.leftRegular k G)) ⟶ Z) : f = 0 :=
  not_not.1 fun hf => hZ (essImage_of_hom_ne_zero h f hf)

end ChecksRepInclusion
