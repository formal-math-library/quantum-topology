import Canon.CategoryTheory.Monoidal.Braided.Centered.RelativeDeligne
import Canon.Models.CategoryTheory.RelativeDeligneRat
import Canon.Models.CategoryTheory.RelativeDeligneKlein

noncomputable section

namespace RelativeDeligneTensorSanity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory CategoryTheory.Pr RelativeDeligneRatModel
open scoped TensorProduct

/-- The relative Deligne tensor product `Vect_ℚ ⊠_{Vect_ℚ} Vect_ℚ = Vect_ℚ` over the braided
lifts of the identity functor: both Müger clauses by symmetry of `Vect_ℚ`, the product and its
tensor structure with `ι = ⊗`.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, Theorem 3.2, pdf p. 18; Brochier–Jordan–Snyder, On dualizability of braided
tensor categories, Definition 2.26, pdf p. 26.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
def vectRelativeDeligne : RelativeDeligneTensorProduct ratId ratId where
  isTransparent_left a := IsTransparent.of_symmetricCategory (ratId.obj a)
  isTransparent_right a := IsTransparent.of_symmetricCategory (ratId.obj a)
  toBalancedTensorStructure := ratBalancedTensorStructure

/-- For EVERY relative product `P` of the identity functors of `Vect_ℚ` (not only the one built
above), `ι(ℚ, ℚ)` is not a zero object: the balanced functor `⊗` factors through `P`'s point by
the universal property, and `ℚ ⊗ ℚ ≅ ℚ` is not zero. A reading that dropped the universal
property (any point, say `0`, with any balanced functor) fails this.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26,
pdf p. 26.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem pt_unit_not_isZero (P : RelativeDeligneTensorProduct ratId ratId) :
    ¬ IsZero ((P.toBalancedTensorStructure.tensor.ι.functor.obj (𝟙_ (ModuleCat.{0} ℚ))).obj
      (𝟙_ (ModuleCat.{0} ℚ))) := fun h => by
  obtain ⟨F, e, -⟩ := P.toBalancedTensorStructure.tensor.exists_iso vectQ ratBalanced
  have : F.functor.Additive := F.additive
  have h1 : IsZero (F.functor.obj
      ((P.toBalancedTensorStructure.tensor.ι.functor.obj (𝟙_ (ModuleCat.{0} ℚ))).obj
        (𝟙_ (ModuleCat.{0} ℚ)))) :=
    F.functor.map_isZero h
  have h2 : IsZero ((𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ) : ModuleCat.{0} ℚ)) :=
    h1.of_iso ((e.app (𝟙_ (ModuleCat.{0} ℚ))).app (𝟙_ (ModuleCat.{0} ℚ))).symm
  exact unit_not_isZero (h2.of_iso (λ_ (𝟙_ (ModuleCat.{0} ℚ))).symm)

/-- At the inhabitant: the point is not zero.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.26,
pdf p. 26.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem vectRelativeDeligne_pt_unit_not_isZero :
    ¬ IsZero ((vectRelativeDeligne.toBalancedTensorStructure.tensor.ι.functor.obj
      (𝟙_ (ModuleCat.{0} ℚ))).obj (𝟙_ (ModuleCat.{0} ℚ))) :=
  pt_unit_not_isZero vectRelativeDeligne

/-- `IsTransparent.of_symmetricCategory` at the plane of `Vect_ℚ`, and the double braiding
computed on `e₀ ⊗ e₁`: the flip twice is the identity.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem plane_isTransparent_apply :
    IsTransparent plane ∧
      ((β_ plane plane).hom ≫ (β_ plane plane).hom).hom
        (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) = Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1 := by
  refine ⟨IsTransparent.of_symmetricCategory plane, ?_⟩
  rw [IsTransparent.of_symmetricCategory plane plane]
  rfl

/-- `RelativeDeligneTensorProduct.nonempty_iff` at the pair of identity functors of `Vect_ℚ`:
from the inhabitant, both Müger clauses and a balanced tensor structure.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, Theorem 3.2, pdf p. 18.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem nonempty_iff_at_vect :
    (∀ a : vectQ, IsTransparent (ratId.obj a)) ∧ (∀ a : vectQ, IsTransparent (ratId.obj a)) ∧
      Nonempty (BalancedTensorStructure (CentralAlgebraStructure.ofBraided ratId).functor
        (CentralAlgebraStructure.ofBraided ratId).functor) :=
  RelativeDeligneTensorProduct.nonempty_iff.1 ⟨vectRelativeDeligne⟩

/-- Degenerate (the Müger clause on `F` collapses, `Vect_ℚ` being symmetric):
`nonempty_iff_of_symmetricCategory` at the pair of identity functors, from the balanced tensor
structure of the support file.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7; Theorem 3.2, pdf p. 18.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem nonempty_of_symmetric_at_vect : Nonempty (RelativeDeligneTensorProduct ratId ratId) :=
  RelativeDeligneTensorProduct.nonempty_iff_of_symmetricCategory.2
    ⟨fun a => IsTransparent.of_symmetricCategory (ratId.obj a), ⟨ratBalancedTensorStructure⟩⟩

/-- GJS p. 7 at the inhabitant, computed (degenerate: `Vect_ℚ` is symmetric, so the conclusion
holds without the Müger clause): the half-braiding of the central structure on the plane with the
plane is `β_{ℚ², ℚ²}⁻¹`, and it sends `e₀ ⊗ e₁` to `e₁ ⊗ e₀`: the switch of factors.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem halfBraiding_plane_apply :
    ((((CentralAlgebraStructure.ofBraided ratId).functor.obj plane).2.β plane).hom).hom
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) =
      (Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) := by
  rw [vectRelativeDeligne.ofBraided_halfBraiding_eq_inv plane plane]
  rfl

/-- GJS p. 7 at the inhabitant (degenerate, as above): `σ_{F a, c} = σ_{c, F a}⁻¹` on the plane,
and the switch of factors is not the identity on `ℚ² ⊗ ℚ²`.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem braiding_plane_ne_id :
    (β_ (ratId.obj plane) plane).hom = (β_ plane (ratId.obj plane)).inv ∧
      (β_ plane plane).hom.hom
          ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) ≠
        (Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) := by
  refine ⟨vectRelativeDeligne.braiding_hom_eq_inv_right plane plane, fun h => ?_⟩
  let φ : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
    TensorProduct.lift ((LinearMap.proj (1 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight
      (LinearMap.proj (0 : Fin 2)))
  have h1 := congrArg φ h
  change φ ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) = _ at h1
  simp [φ] at h1

/-- The non-example, applied at a concrete input: over the non-symmetric `KleinRep`, the braided
functor `inclF : Rep(ℤ/2) → KleinRep` leaves the Müger centre, so there is no relative product
for the pair `(𝟭, inclF)`: the Müger clause on `F` refuses it. Without the clause, refusal
would need the absence of a balanced tensor structure, which is not shown.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem isEmpty_at_klein :
    IsEmpty (RelativeDeligneTensorProduct (𝟭 (KleinTwistedModel.repPr : Type 1))
      KleinTwistedModel.inclF) :=
  RelativeDeligneTensorProduct.isEmpty_of_not_isTransparent_right KleinTwistedModel.sgnA
    KleinTwistedModel.not_isTransparent_inclF_sgnA

/-- `nonempty_iff` at the same pair: its Müger clause on `F` fails, so no product exists.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7; Theorem 3.2, pdf p. 18.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem not_nonempty_at_klein :
    ¬ Nonempty (RelativeDeligneTensorProduct (𝟭 (KleinTwistedModel.repPr : Type 1))
      KleinTwistedModel.inclF) := fun hP =>
  KleinTwistedModel.not_isTransparent_inclF_sgnA
    ((RelativeDeligneTensorProduct.nonempty_iff.1 hP).2.1 KleinTwistedModel.sgnA)

end RelativeDeligneTensorSanity

end
