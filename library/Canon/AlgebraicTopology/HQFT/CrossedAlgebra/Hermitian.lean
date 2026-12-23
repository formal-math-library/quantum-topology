import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra
import Mathlib.Algebra.Module.LinearMap.Star
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.Complex.Basic

noncomputable section

open CategoryTheory

universe w

namespace CrossedGroupAlgebra

variable {π K L : Type*} [Group π] [CommRing K] [StarRing K] [Ring L] [Algebra K L]

/-- The laws making an antilinear map `a ↦ ā` of a crossed π-algebra `(L, 𝒜, η, φ)` a Hermitian
structure: it is an involution (`ā̄ = a`) and an antiautomorphism (`(ab)̄ = b̄ ā`), commutes with
the action (`φβ(a)̄ = φβ(ā)`), transforms `η` into its conjugate (`η(ā, b̄) = conj η(a, b)`) and
sends `Lα` into `L_{α⁻¹}`. Antilinearity `(k a)̄ = k̄ ā` is the type `L →ₗ⋆[K] L`.
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
structure IsHermitianStructure (𝒜 : π → Submodule K L) (η : LinearMap.BilinForm K L)
    (φ : π →* L ≃ₐ[K] L) (bar : L →ₗ⋆[K] L) : Prop where
  /-- The involution is involutive. -/
  bar_bar : ∀ a : L, bar (bar a) = a
  /-- The involution is an antiautomorphism. -/
  bar_mul : ∀ a b : L, bar (a * b) = bar b * bar a
  /-- The involution commutes with the action of π. -/
  bar_action : ∀ (β : π) (a : L), bar (φ β a) = φ β (bar a)
  /-- The involution transforms `η` into its conjugate. -/
  form_bar : ∀ a b : L, η (bar a) (bar b) = star (η a b)
  /-- The involution sends `Lα` into `L_{α⁻¹}`. -/
  bar_mem : ∀ ⦃α : π⦄ ⦃a : L⦄, a ∈ 𝒜 α → bar a ∈ 𝒜 α⁻¹

end CrossedGroupAlgebra

section Hermitian

variable {π K L : Type*} [Group π] [CommRing K] [StarRing K] [Ring L] [Algebra K L]

/-- A Hermitian crossed π-algebra over a commutative ring with involution `K`: a crossed
π-algebra `(L, 𝒜, η, φ)` with an involutive antilinear antiautomorphism `a ↦ ā` commuting with
the action, transforming `η` into `conj η` and sending `Lα` into `L_{α⁻¹}`.
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-hermitian-crossed-pi-algebra. -/
structure IsHermitianCrossedGroupAlgebra (𝒜 : π → Submodule K L) (η : LinearMap.BilinForm K L)
    (φ : π →* L ≃ₐ[K] L) (bar : L →ₗ⋆[K] L) : Prop
    extends IsCrossedGroupAlgebra 𝒜 η φ, CrossedGroupAlgebra.IsHermitianStructure 𝒜 η φ bar

end Hermitian

/-- A unitary crossed π-algebra: a Hermitian crossed π-algebra over `ℂ` (complex conjugation)
whose Hermitian form `(a, b) ↦ η(a, b̄)` is positive definite, `η(a, ā) > 0` for `a ≠ 0`
(`η(a, ā)` is real by the Hermitian laws; its real part is what is compared).
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-unitary-crossed-pi-algebra. -/
structure IsUnitaryCrossedGroupAlgebra {π L : Type*} [Group π] [Ring L] [Algebra ℂ L]
    (𝒜 : π → Submodule ℂ L) (η : LinearMap.BilinForm ℂ L) (φ : π →* L ≃ₐ[ℂ] L)
    (bar : L →ₗ⋆[ℂ] L) : Prop extends IsHermitianCrossedGroupAlgebra 𝒜 η φ bar where
  /-- The Hermitian form `η(a, b̄)` is positive definite. -/
  form_bar_pos : ∀ a : L, a ≠ 0 → 0 < (η a (bar a)).re

variable (π K : Type*) [Group π] [CommRing K] [StarRing K] in
/-- An object of `HQ2(π)`: a crossed π-algebra over `K` with a Hermitian structure.
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-category-of-hermitian-crossed-pi-algebras-hq2-pi. -/
structure HermitianCrossedGroupAlgebraCat extends CrossedGroupAlgebraCat.{w} π K where
  /-- The involution `a ↦ ā`. -/
  bar : carrier →ₗ⋆[K] carrier
  /-- The involution is a Hermitian structure. -/
  isHermitian : CrossedGroupAlgebra.IsHermitianStructure grading form action bar

namespace HermitianCrossedGroupAlgebraCat

variable {π K : Type*} [Group π] [CommRing K] [StarRing K]

/-- A morphism of `HQ2(π)`: a morphism of crossed π-algebras (in `Q2(π; K)`) commuting with the
involutions, `f(ā) = f(a)̄`.
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-category-of-hermitian-crossed-pi-algebras-hq2-pi. -/
@[ext]
structure Hom (X Y : HermitianCrossedGroupAlgebraCat.{w} π K) where
  /-- The underlying morphism of crossed π-algebras. -/
  toHom : X.toCrossedGroupAlgebraCat ⟶ Y.toCrossedGroupAlgebraCat
  /-- The morphism commutes with the involutions. -/
  map_bar : ∀ x : X.carrier, toHom.hom (X.bar x) = Y.bar (toHom.hom x)

/-- The category `HQ2(π)` of Hermitian crossed π-algebras over `K`.
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-category-of-hermitian-crossed-pi-algebras-hq2-pi. -/
instance : Category (HermitianCrossedGroupAlgebraCat.{w} π K) where
  Hom := Hom
  id X := ⟨𝟙 X.toCrossedGroupAlgebraCat, fun _ => rfl⟩
  comp f g := ⟨f.toHom ≫ g.toHom,
    fun x => (congrArg g.toHom.hom (f.map_bar x)).trans (g.map_bar _)⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- An object of `HQ2(π)` over `ℂ` is unitary if its data form a unitary crossed π-algebra.
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-category-of-unitary-crossed-pi-algebras-uq2-pi. -/
def IsUnitary (X : HermitianCrossedGroupAlgebraCat.{w} π ℂ) : Prop :=
  IsUnitaryCrossedGroupAlgebra X.grading X.form X.action X.bar

end HermitianCrossedGroupAlgebraCat

variable (π : Type*) [Group π] in
/-- The category `UQ2(π)` of unitary crossed π-algebras: the full subcategory of `HQ2(π)` (over
`ℂ`) on the unitary objects, morphisms being those of crossed π-algebras commuting with the
involutions.
See more: turaev-hqft-dimension-2-group-algebras, §6.1, unnumbered (p. 38).
Catalogue: qt-def-category-of-unitary-crossed-pi-algebras-uq2-pi. -/
abbrev UnitaryCrossedGroupAlgebraCat :=
  ObjectProperty.FullSubcategory
    (C := HermitianCrossedGroupAlgebraCat.{w} π ℂ) HermitianCrossedGroupAlgebraCat.IsUnitary

namespace CrossedGroupAlgebra

section Deformed

variable {π π' K : Type*} [Group π] [Group π'] [CommRing K]

variable (K) in
/-- The restriction `K[π'] → K[H]` to the kernel `H = ker q`, `a ↦ a|_H`; on the push-forward
grading it is the projection onto the degree-one piece `L₁ = K[H]`.
See more: turaev-hqft-dimension-2-group-algebras, §10.3, deformation of the inner product
(unnumbered).
Catalogue: qt-con-deformed-inner-product-on-the-crossed-group-algebra-k. -/
def kernelRestrict (q : π' →* π) : MonoidAlgebra K π' →ₗ[K] MonoidAlgebra K q.ker :=
  (MonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    Finsupp.lcomapDomain (Subtype.val : q.ker → π') Subtype.val_injective ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The deformed inner product `η_μ(a, b) = μ((a b)|_H, 1)` on `L = K[π']`, `H = ker q`: on
`Lα × Lβ` it vanishes if `αβ ≠ 1`, and for `a ∈ Lα`, `b ∈ L_{α⁻¹}` it is `μ(a b, 1_L)`.
See more: turaev-hqft-dimension-2-group-algebras, §10.3, deformation of the inner product
(unnumbered).
Catalogue: qt-con-deformed-inner-product-on-the-crossed-group-algebra-k. -/
def deformedForm (q : π' →* π) (μ : LinearMap.BilinForm K (MonoidAlgebra K q.ker)) :
    LinearMap.BilinForm K (MonoidAlgebra K π') :=
  (LinearMap.mul K (MonoidAlgebra K π')).compr₂ (μ.flip 1 ∘ₗ kernelRestrict K q)

end Deformed

variable (K π' : Type*) [CommRing K] [StarRing K] [Group π'] in
/-- The antilinear involution of `K[π']` sending each `u ∈ π'` to `u⁻¹`: `Σ k_u u ↦ Σ k̄_u u⁻¹`;
with `η_μ` it is a Hermitian structure when `μ(u⁻¹, v⁻¹) = conj μ(u, v)` on `H`.
See more: turaev-hqft-dimension-2-group-algebras, §10.3, Hermitian structure (unnumbered).
Catalogue: qt-con-hermitian-structure-on-the-deformed-crossed-group-algebra. -/
def groupRingStar : MonoidAlgebra K π' →ₗ⋆[K] MonoidAlgebra K π' where
  toFun a := .ofCoeff ((a.coeff.mapRange star (star_zero K)).equivMapDomain (Equiv.inv π'))
  map_add' a b := by
    ext u
    simp only [MonoidAlgebra.coeff_add, Finsupp.equivMapDomain_apply, Equiv.inv_symm,
      Equiv.inv_apply, Finsupp.mapRange_apply, Finsupp.coe_add, Pi.add_apply, star_add]
  map_smul' k a := by
    ext u
    simp only [MonoidAlgebra.coeff_smul, Finsupp.equivMapDomain_apply, Equiv.inv_symm,
      Equiv.inv_apply, Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      star_mul', starRingEnd_apply]

end CrossedGroupAlgebra

end
