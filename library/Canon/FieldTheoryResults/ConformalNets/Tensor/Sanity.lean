/-
Tests for the tensor products of morphisms.
-/
import Canon.FieldTheoryResults.ConformalNets.Tensor
import Canon.ConformalNet.SectorTensor
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Exchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Reassociation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.RightUnit
import Canon.Lemmas.VonNeumann.SpatialTensor.Hilbert
import Canon.Lemmas.VonNeumann.SpatialTensor.Slice
import Canon.Models.ConformalNet.ConstantDefect

/-!
# Tests for the tensor products of morphisms

* Any two homomorphisms have exactly one tensor product, however the source and the target are
  identified with spatial tensor products; it is bijective if they are, and that of a map and an
  identity only if the map is. That of the exchange of the entries of `ℂ²` with an identity is not
  the identity.
* The factors can be exchanged, the brackets moved and a factor of scalars removed in exactly one
  way, and these maps are isomorphisms. The identity of `ℂ² ⊗ ℂ²` is no exchange. Moving the
  brackets by the identity is the relation between four tensor products of nets that their duality
  uses.
* Moving the brackets carries `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`, and removing a scalar factor carries
  `x ⊗ c` to `c x`. Neither can be combined with an exchange, of two factors or of the entries of
  `ℂ²`. The factor `ℂ` can be removed from every algebra, and a factor `ℂ²` from none; moving the
  brackets and removing a factor of scalars satisfy the triangle identity.
* The same holds for bounded operators, with a line in place of the scalars, and the tensor product
  is that of intertwiners of sectors. Moving the brackets of numbers is the identity, and for four
  factors it satisfies the pentagon identity. Removing a line is unitary, and two lines can be
  removed at once or one after the other.
* Tensor products of operators are compatible with composites and adjoints, their norm is the
  product of the norms, and a nonzero one determines its factors up to a scalar. On `ℂ² ⊗ ℂ²` that
  of the identity and a projection is neither that of the projection and the identity nor that of
  two identities.
-/

noncomputable section

namespace FieldTheoryResults.ConformalNets.TensorTests

open VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {M M' N N' R : VonNeumannAlgCat.{0}}

/-- The spatial tensor product as a bundled algebra. -/
abbrev tens (M N : VonNeumannAlgCat.{0}) : VonNeumannAlgCat.{0} :=
  ⟨HilbertTensor M.space N.space, spatialTensor M.alg N.alg⟩

/-- The identification of the bundled tensor product with the spatial one. -/
abbrev tensId (M N : VonNeumannAlgCat.{0}) :
    NormalStarAlgHom (tens M N).alg (spatialTensor M.alg N.alg) :=
  NormalStarAlgHom.id _

section Identified

variable {T T' : VonNeumannAlgCat.{0}} {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
  {ι' : NormalStarAlgHom T'.alg (spatialTensor M'.alg N'.alg)} {φ : NormalStarAlgHom M.alg M'.alg}
  {ψ : NormalStarAlgHom N.alg N'.alg} {χ : NormalStarAlgHom T.alg T'.alg}

/-- **The identifications turn a tensor product of maps into the spatial one,** the map `Φ` that is
`φ` on the first factor and `ψ` on the second. -/
theorem isTensorMap_commutes
    {Φ : NormalStarAlgHom (spatialTensor M.alg N.alg) (spatialTensor M'.alg N'.alg)}
    (hl : ∀ x, Φ (leftFactor _ x) = leftFactor _ (φ x))
    (hr : ∀ y, Φ (rightFactor _ y) = rightFactor _ (ψ y)) (h : IsTensorMap ι ι' φ ψ χ)
    (z : T.Elements) : ι' (χ z) = Φ (ι z) := by
  obtain ⟨σ, hσ, hσ'⟩ := ι.exists_inverse h.source
  have e : ι'.comp (χ.comp σ) = Φ := spatialTensor_hom_ext
    (fun x => (h.left _ x (congrArg (fun f => f (leftFactor _ x)) hσ')).trans (hl x).symm)
    fun y => (h.right _ y (congrArg (fun f => f (rightFactor _ y)) hσ')).trans (hr y).symm
  rw [← e]
  exact congrArg (fun w => ι' (χ w)) (congrArg (fun f => f z) hσ).symm

/-- **Any two homomorphisms have exactly one tensor product** between two algebras identified with
spatial tensor products. -/
theorem existsUnique_isTensorMap (hι : Function.Bijective ι.toStarAlgHom)
    (hι' : Function.Bijective ι'.toStarAlgHom) (φ : NormalStarAlgHom M.alg M'.alg)
    (ψ : NormalStarAlgHom N.alg N'.alg) : ∃! χ, IsTensorMap ι ι' φ ψ χ := by
  obtain ⟨Φ, hl, hr⟩ := NormalStarAlgHom.exists_tensor φ ψ
  obtain ⟨ρ, -, hρ⟩ := ι'.exists_inverse hι'
  have hρ' : ∀ w, ι' (ρ w) = w := fun w => congrArg (fun f => f w) hρ
  refine ⟨ρ.comp (Φ.comp ι), ⟨fun z x h => (hρ' _).trans ?_, fun z y h => (hρ' _).trans ?_, hι,
    hι'⟩, fun χ h => NormalStarAlgHom.ext fun z =>
      hι'.1 ((isTensorMap_commutes hl hr h z).trans (hρ' _).symm)⟩
  · exact (congrArg (fun w => Φ w) h).trans (hl x)
  · exact (congrArg (fun w => Φ w) h).trans (hr y)

/-- **Tensor products of isomorphisms are isomorphisms.** -/
theorem bijective_of_isTensorMap (hφ : Function.Bijective φ.toStarAlgHom)
    (hψ : Function.Bijective ψ.toStarAlgHom) (h : IsTensorMap ι ι' φ ψ χ) :
    Function.Bijective χ.toStarAlgHom := by
  obtain ⟨Φ, hΦ, hl, hr⟩ := NormalStarAlgHom.exists_tensor_bijective φ ψ hφ hψ
  have e : ι'.toStarAlgHom ∘ χ.toStarAlgHom = Φ.toStarAlgHom ∘ ι.toStarAlgHom :=
    funext (isTensorMap_commutes hl hr h)
  exact (Function.Bijective.of_comp_iff' h.target _).1 (e ▸ hΦ.comp h.source)

/-- **A map is an isomorphism if and only if its tensor product with an identity is one.** -/
theorem bijective_iff_of_isTensorMap_id [Nontrivial N.space]
    {ι' : NormalStarAlgHom T'.alg (spatialTensor M'.alg N.alg)}
    (h : IsTensorMap ι ι' φ (NormalStarAlgHom.id N.alg) χ) :
    Function.Bijective χ.toStarAlgHom ↔ Function.Bijective φ.toStarAlgHom := by
  refine ⟨fun hχ => ⟨fun x y hxy => ?_, fun x => ?_⟩,
    fun hφ => bijective_of_isTensorMap hφ Function.bijective_id h⟩
  · obtain ⟨z, hz⟩ := h.source.2 (leftFactor _ x)
    obtain ⟨w, hw⟩ := h.source.2 (leftFactor _ y)
    have e : z = w := hχ.1 (h.target.1 ((h.left z x hz).trans
      ((congrArg (leftFactor N.alg) hxy).trans (h.left w y hw).symm)))
    exact injective_leftFactorHom (hz.symm.trans ((congrArg ι.toStarAlgHom e).trans hw))
  · obtain ⟨Φ, hl, hr⟩ := NormalStarAlgHom.exists_tensor φ (NormalStarAlgHom.id N.alg)
    obtain ⟨w, hw⟩ := h.target.2 (leftFactor _ x)
    obtain ⟨z, rfl⟩ := hχ.2 w
    obtain ⟨η, hη⟩ := exists_ne (0 : N.space)
    have h1 := leftSlice_map_tensor φ Φ hl hr η η (ι z)
    rw [← isTensorMap_commutes hl hr h z, show ι' (χ z) = leftFactor _ x from hw] at h1
    have h2 : leftSlice η η (leftAmp x.1) = ⟪η, η⟫_ℂ • x.1 := by
      rw [HilbertTensor.leftAmp_eq_map, leftSlice_map, one_apply_eq_self]
    exact ⟨(⟪η, η⟫_ℂ)⁻¹ • leftSliceHom M.alg N.alg η η (ι z), (map_smul φ.toStarAlgHom _ _).trans
      ((inv_smul_eq_iff₀ (inner_self_ne_zero.2 hη)).2 (Subtype.ext (h1.symm.trans h2)))⟩

/-- Seen through the exchange of the factors, the product of `φ` and `ψ` is that of `ψ` and `φ`. -/
theorem isTensorMap_exchange {χ : NormalStarAlgHom (tens M N).alg (tens M' N').alg}
    (h : IsTensorMap (tensId M N) (tensId M' N') φ ψ χ) :
    IsTensorMap (T := tens M N) (T' := tens M' N') (exchangeHom M.alg N.alg)
      (exchangeHom M'.alg N'.alg) ψ φ χ where
  left z y hz := exchangeHom_eq_leftFactor_iff.2 (h.right z y (exchangeHom_eq_leftFactor_iff.1 hz))
  right z x hz :=
    exchangeHom_eq_rightFactor_iff.2 (h.left z x (exchangeHom_eq_rightFactor_iff.1 hz))
  source := bijective_exchangeHom _ _
  target := bijective_exchangeHom _ _

end Identified

/-- The tensor product of two identities is the identity. -/
theorem isTensorMap_id :
    IsTensorMap (tensId M N) (tensId M N) (NormalStarAlgHom.id _) (NormalStarAlgHom.id _)
      (NormalStarAlgHom.id _) :=
  ⟨fun _ _ h => h, fun _ _ h => h, Function.bijective_id, Function.bijective_id⟩

/-- The identity tensored with itself is no product of the exchange of the entries with it. -/
theorem not_isTensorMap_swap :
    ¬IsTensorMap (tensId Constant.diagAlgebra Constant.diagAlgebra)
      (tensId Constant.diagAlgebra Constant.diagAlgebra) Constant.swap (NormalStarAlgHom.id _)
      (NormalStarAlgHom.id _) := fun h =>
  haveI : Nontrivial Constant.diagAlgebra.space := inferInstanceAs (Nontrivial StandardForm.C2)
  Constant.swap_firstProjection_ne
    (injective_leftFactorHom (M := Constant.diagAlgebra.alg) (N := Constant.diagAlgebra.alg)
      (h.1 (leftFactor _ Constant.firstProjection) Constant.firstProjection rfl)).symm

/-! ### The exchange of the factors -/

/-- **The exchange of the factors is an exchange.** -/
theorem isExchangeMap_exchangeHom :
    IsExchangeMap (tensId M N) (tensId N M) (exchangeHom M.alg N.alg) :=
  ⟨fun z x h => by rw [show z = leftFactor _ x from h]; exact exchangeHom_leftFactor x,
    fun z y h => by rw [show z = rightFactor _ y from h]; exact exchangeHom_rightFactor y,
    Function.bijective_id, Function.bijective_id⟩

section Exchange

variable {T T' : VonNeumannAlgCat.{0}} {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
  {ι' : NormalStarAlgHom T'.alg (spatialTensor N.alg M.alg)}

/-- **The factors can be exchanged in exactly one way**, between two algebras identified with their
tensor products in the two orders. -/
theorem existsUnique_isExchangeMap (hι : Function.Bijective ι.toStarAlgHom)
    (hι' : Function.Bijective ι'.toStarAlgHom) : ∃! χ, IsExchangeMap ι ι' χ :=
  (exists_isExchangeMap hι hι').imp fun _ h => ⟨h.2, fun _ h' => h'.hom_eq hι hι' h.2⟩

/-- **Exchanges are isomorphisms.** -/
theorem bijective_of_isExchangeMap {χ : NormalStarAlgHom T.alg T'.alg} (h : IsExchangeMap ι ι' χ) :
    Function.Bijective χ.toStarAlgHom := by
  obtain ⟨Φ, hΦ, h'⟩ := exists_isExchangeMap h.source h.target
  rwa [h.hom_eq h.source h.target h']

end Exchange

/-- The identity of `ℂ² ⊗ ℂ²` is no exchange. -/
theorem not_isExchangeMap_id :
    ¬IsExchangeMap (tensId Constant.diagAlgebra Constant.diagAlgebra)
      (tensId Constant.diagAlgebra Constant.diagAlgebra) (NormalStarAlgHom.id _) := fun h => by
  have h1 : leftFactor Constant.diagAlgebra.alg Constant.firstProjection =
      rightFactor Constant.diagAlgebra.alg Constant.firstProjection :=
    h.1 (leftFactor _ Constant.firstProjection) Constant.firstProjection rfl
  let e₀ : StandardForm.C2 := EuclideanSpace.single 0 1
  let e₁ : StandardForm.C2 := EuclideanSpace.single 1 1
  have hl : StandardForm.diagOp ![1, 0] e₀ = e₀ := by
    ext i; fin_cases i <;> simp [e₀, StandardForm.diagOp_apply]
  have hr : StandardForm.diagOp ![1, 0] e₁ = 0 := by
    ext i; fin_cases i <;> simp [e₁, StandardForm.diagOp_apply]
  have h2 := congrArg (fun z : (tens Constant.diagAlgebra Constant.diagAlgebra).Elements =>
    ⟪tensorVector e₀ e₁, (z.1 : HilbertTensor StandardForm.C2 StandardForm.C2 →L[ℂ] _)
      (tensorVector e₀ e₁)⟫_ℂ) h1
  change ⟪tensorVector e₀ e₁, leftAmp (StandardForm.diagOp ![1, 0]) (tensorVector e₀ e₁)⟫_ℂ =
    ⟪tensorVector e₀ e₁, rightAmp (StandardForm.diagOp ![1, 0]) (tensorVector e₀ e₁)⟫_ℂ at h2
  rw [leftAmp_tensorVector, rightAmp_tensorVector, hl, hr, HilbertTensor.inner_tensorVector,
    HilbertTensor.inner_tensorVector, inner_zero_right, mul_zero] at h2
  simp [e₀, e₁] at h2

/-! ### Moving the brackets -/

section Reassociation

variable {T U P P' : VonNeumannAlgCat.{0}} {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
  {π : NormalStarAlgHom P.alg (spatialTensor T.alg R.alg)}
  {κ : NormalStarAlgHom U.alg (spatialTensor N.alg R.alg)}
  {π' : NormalStarAlgHom P'.alg (spatialTensor M.alg U.alg)}

/-- **The brackets can be moved in exactly one way.** -/
theorem existsUnique_isReassociationMap (hι : Function.Bijective ι.toStarAlgHom)
    (hπ : Function.Bijective π.toStarAlgHom) (hκ : Function.Bijective κ.toStarAlgHom)
    (hπ' : Function.Bijective π'.toStarAlgHom) : ∃! χ, IsReassociationMap ι π κ π' χ :=
  (exists_isReassociationMap hι hπ hκ hπ').imp fun _ h =>
    ⟨h.2, fun _ h' => h'.hom_eq hι hπ hκ hπ' h.2⟩

/-- **Moving the brackets is an isomorphism.** -/
theorem bijective_of_isReassociationMap {χ : NormalStarAlgHom P.alg P'.alg}
    (h : IsReassociationMap ι π κ π' χ) : Function.Bijective χ.toStarAlgHom := by
  obtain ⟨Φ, hΦ, h'⟩ := exists_isReassociationMap h.source_left h.source h.target_right h.target
  rwa [h.hom_eq h.source_left h.source h.target_right h.target h']

/-- **The element `(x ⊗ y) ⊗ z` goes to `x ⊗ (y ⊗ z)`.** -/
theorem apply_of_isReassociationMap {χ : NormalStarAlgHom P.alg P'.alg}
    (h : IsReassociationMap ι π κ π' χ) {x : M.Elements} {y : N.Elements} {z : R.Elements}
    {a : T.Elements} {b : U.Elements} {p : P.Elements}
    (ha : ι a = leftFactor _ x * rightFactor _ y) (hb : κ b = leftFactor _ y * rightFactor _ z)
    (hp : π p = leftFactor _ a * rightFactor _ z) :
    π' (χ p) = leftFactor _ x * rightFactor _ b := by
  obtain ⟨a₁, ha₁⟩ := h.source_left.2 (leftFactor _ x)
  obtain ⟨a₂, ha₂⟩ := h.source_left.2 (rightFactor _ y)
  obtain ⟨p₁, hp₁⟩ := h.source.2 (leftFactor _ a₁)
  obtain ⟨p₂, hp₂⟩ := h.source.2 (leftFactor _ a₂)
  obtain ⟨p₃, hp₃⟩ := h.source.2 (rightFactor _ z)
  obtain ⟨b₁, hb₁⟩ := h.target_right.2 (leftFactor _ y)
  obtain ⟨b₂, hb₂⟩ := h.target_right.2 (rightFactor _ z)
  obtain rfl : a = a₁ * a₂ := h.source_left.1 (ha.trans (by rw [map_mul, ha₁, ha₂]))
  obtain rfl : b = b₁ * b₂ := h.target_right.1 (hb.trans (by rw [map_mul, hb₁, hb₂]))
  obtain rfl : p = p₁ * p₂ * p₃ := h.source.1 (hp.trans (by
    rw [map_mul, map_mul, hp₁, hp₂, hp₃]
    exact congrArg (· * _) (map_mul (leftFactorHom T.alg R.alg).toStarAlgHom a₁ a₂)))
  let f := π'.toStarAlgHom.comp χ.toStarAlgHom
  calc f (p₁ * p₂ * p₃) = f p₁ * f p₂ * f p₃ := by rw [map_mul, map_mul]
    _ = leftFactor _ x * rightFactor _ b₁ * rightFactor _ b₂ :=
      congrArg₂ (· * ·) (congrArg₂ (· * ·) (h.left _ _ _ ha₁ hp₁) (h.middle _ _ _ _ ha₂ hp₂ hb₁))
        (h.right _ _ _ hp₃ hb₂)
    _ = leftFactor _ x * rightFactor _ (b₁ * b₂) := (mul_assoc _ _ _).trans
      (congrArg (_ * ·) (map_mul (rightFactorHom M.alg U.alg).toStarAlgHom b₁ b₂).symm)

end Reassociation

open Constant (diagAlgebra) in
/-- **Moving the brackets after an exchange of the first two factors** of `(ℂ² ⊗ ℂ²) ⊗ ℂ²` moves
more than the brackets. -/
theorem not_isReassociationMap_exchange
    {e : NormalStarAlgHom (tens (tens diagAlgebra diagAlgebra) diagAlgebra).alg
      (tens (tens diagAlgebra diagAlgebra) diagAlgebra).alg}
    (he : IsTensorMap (tensId _ _) (tensId _ _) (exchangeHom diagAlgebra.alg diagAlgebra.alg)
      (NormalStarAlgHom.id _) e)
    {χ : NormalStarAlgHom (tens (tens diagAlgebra diagAlgebra) diagAlgebra).alg
      (tens diagAlgebra (tens diagAlgebra diagAlgebra)).alg}
    (h : IsReassociationMap (tensId _ _) (tensId _ _) (tensId _ _) (tensId _ _) χ) :
    ¬IsReassociationMap (tensId _ _) (tensId _ _) (tensId _ _) (tensId _ _) (χ.comp e) :=
  fun h' => by
  have : Nontrivial diagAlgebra.space := inferInstanceAs (Nontrivial StandardForm.C2)
  have h1 : χ.comp e = χ :=
    h'.hom_eq h.source_left h.source h.target_right h.target h
  have h2 (w) : e w = w :=
    (bijective_of_isReassociationMap h).1 (congrArg (fun f => f w) h1)
  have h3 : exchangeHom diagAlgebra.alg diagAlgebra.alg = NormalStarAlgHom.id _ :=
    NormalStarAlgHom.ext fun a => injective_leftFactorHom
      ((he.left (leftFactor _ a) a rfl).symm.trans (h2 _))
  exact not_isExchangeMap_id (h3 ▸ isExchangeMap_exchangeHom)

/-- **By the identity it is the associativity relation of tensor products of nets.** -/
theorem isAssociated_iff {A B C T U P : Net} (τ : Net.TensorProduct A B T)
    (σ : Net.TensorProduct B C U) (π : Net.TensorProduct T C P) (π' : Net.TensorProduct A U P) :
    τ.IsAssociated σ π π' ↔ ∀ I,
      IsReassociationMap (τ.iso I) (π.iso I) (σ.iso I) (π'.iso I) (NormalStarAlgHom.id _) :=
  forall_congr' fun I => ⟨fun h => ⟨h.1, h.2.1, h.2.2, τ.bijective I, π.bijective I, σ.bijective I,
    π'.bijective I⟩, fun h => ⟨h.left, h.middle, h.right⟩⟩

/-! ### Removing a trivial factor -/

section RightUnit

variable {S T : VonNeumannAlgCat.{0}} {ι : NormalStarAlgHom T.alg (spatialTensor M.alg S.alg)}

/-- **A factor of scalars can be removed in exactly one way.** -/
theorem existsUnique_isRightUnitMap [Nontrivial S.space] (hS : ∀ y : S.Elements, ∃ c : ℂ, y = c • 1)
    (hι : Function.Bijective ι.toStarAlgHom) : ∃! χ, IsRightUnitMap ι χ :=
  (exists_isRightUnitMap hS hι).imp fun _ h => ⟨h.2, fun _ h' => h'.hom_eq h.2⟩

/-- **The removal of a trivial factor is an isomorphism.** -/
theorem bijective_of_isRightUnitMap {χ : NormalStarAlgHom T.alg M.alg} (h : IsRightUnitMap ι χ) :
    Function.Bijective χ.toStarAlgHom := by
  refine ⟨fun z w hzw => h.source.1 ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := surjective_leftFactorHom h.scalar (ι z)
    obtain ⟨y, hy⟩ := surjective_leftFactorHom h.scalar (ι w)
    have e : x = y := (h.left z x hx.symm).symm.trans (hzw.trans (h.left w y hy.symm))
    exact hx.symm.trans ((congrArg (leftFactorHom M.alg S.alg).toStarAlgHom e).trans hy)
  · obtain ⟨z, hz⟩ := h.source.2 (leftFactor _ x)
    exact ⟨z, h.left z x hz⟩

/-- **The element `x ⊗ c` goes to `c x`.** -/
theorem apply_of_isRightUnitMap {χ : NormalStarAlgHom T.alg M.alg} (h : IsRightUnitMap ι χ)
    {x : M.Elements} {c : ℂ} {z : T.Elements}
    (hz : ι z = leftFactor _ x * rightFactor _ (c • 1 : S.Elements)) : χ z = c • x := by
  refine h.left z _ (hz.trans ?_)
  have h1 : rightFactor M.alg (c • 1 : S.Elements) = c • 1 :=
    (map_smul (rightFactorHom M.alg S.alg).toStarAlgHom c 1).trans
      (congrArg (c • ·) (map_one (rightFactorHom M.alg S.alg).toStarAlgHom))
  rw [h1, mul_smul_comm, mul_one]
  exact (map_smul (leftFactorHom M.alg S.alg).toStarAlgHom c x).symm

end RightUnit

/-- **The source's case:** from `M ⊗ ℂ` the factor `ℂ` can be removed, and in one way only. -/
theorem existsUnique_isRightUnitMap_complex (M : VonNeumannAlgCat.{0}) :
    ∃! χ : NormalStarAlgHom (tens M scalarAlgebra).alg M.alg,
      IsRightUnitMap (tensId M scalarAlgebra) χ := by
  have : Nontrivial scalarAlgebra.space := inferInstanceAs (Nontrivial ℂ)
  exact existsUnique_isRightUnitMap TensorUnit.isScalar_scalarAlgebra Function.bijective_id

/-- **A factor `ℂ²` is not trivial** and cannot be removed. -/
theorem not_isRightUnitMap_diagAlgebra
    (χ : NormalStarAlgHom (tens M Constant.diagAlgebra).alg M.alg) :
    ¬IsRightUnitMap (tensId M Constant.diagAlgebra) χ := fun h => by
  obtain ⟨c, hc⟩ := h.scalar Constant.firstProjection
  refine Constant.swap_firstProjection_ne ?_
  rw [hc]
  exact (map_smul Constant.swap.toStarAlgHom c 1).trans
    (congrArg (c • ·) (map_one Constant.swap.toStarAlgHom))

/-- **The removal of the line from `ℂ² ⊗ ℂ`, followed by the exchange of the two entries,** removes
no trivial factor. -/
theorem not_isRightUnitMap_swap
    {χ : NormalStarAlgHom (tens Constant.diagAlgebra scalarAlgebra).alg Constant.diagAlgebra.alg}
    (h : IsRightUnitMap (tensId _ _) χ) :
    ¬IsRightUnitMap (tensId _ _) (Constant.swap.comp χ) := fun h' =>
  Constant.swap_firstProjection_ne ((congrArg Constant.swap.toStarAlgHom
    (h.left (leftFactor _ Constant.firstProjection) _ rfl)).symm.trans (h'.left _ _ rfl))

/-- **The factor `ℂ` is removed from `ℂ² ⊗ ℂ`, and the exchange of the two entries after it** is no
such removal. -/
theorem exists_isRightUnitMap_and_not_swap :
    ∃ χ : NormalStarAlgHom (tens Constant.diagAlgebra scalarAlgebra).alg Constant.diagAlgebra.alg,
      IsRightUnitMap (tensId _ _) χ ∧ ¬IsRightUnitMap (tensId _ _) (Constant.swap.comp χ) :=
  (existsUnique_isRightUnitMap_complex Constant.diagAlgebra).exists.imp fun _ h =>
    ⟨h, not_isRightUnitMap_swap h⟩

/-- **The triangle identity:** removing the scalars `S` from `(M ⊗ S) ⊗ N` is moving the brackets
and then removing them from `M ⊗ (S ⊗ N)`, on the left of `N`. -/
theorem triangle_of_isRightUnitMap {S T U U' P P' Q : VonNeumannAlgCat.{0}}
    {ι : NormalStarAlgHom T.alg (spatialTensor M.alg S.alg)}
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg N.alg)}
    {κ : NormalStarAlgHom U.alg (spatialTensor S.alg N.alg)}
    {κ' : NormalStarAlgHom U'.alg (spatialTensor N.alg S.alg)}
    {π' : NormalStarAlgHom P'.alg (spatialTensor M.alg U.alg)}
    {θ : NormalStarAlgHom Q.alg (spatialTensor M.alg N.alg)}
    {a : NormalStarAlgHom P.alg P'.alg} (ha : IsReassociationMap ι π κ π' a)
    {r : NormalStarAlgHom T.alg M.alg} (hr : IsRightUnitMap ι r)
    {s : NormalStarAlgHom U.alg U'.alg} (hs : IsExchangeMap κ κ' s)
    {r' : NormalStarAlgHom U'.alg N.alg} (hr' : IsRightUnitMap κ' r')
    {f : NormalStarAlgHom P.alg Q.alg} (hf : IsTensorMap π θ r (NormalStarAlgHom.id _) f)
    {g : NormalStarAlgHom P'.alg Q.alg}
    (hg : IsTensorMap π' θ (NormalStarAlgHom.id _) (r'.comp s) g) : g.comp a = f := by
  refine (existsUnique_isTensorMap hf.source hf.target _ _).unique
    ⟨fun z b hz => ?_, fun z y hz => ?_, hf.source, hf.target⟩ hf
  · obtain ⟨x, hx⟩ := surjective_leftFactorHom hr.scalar (ι b)
    have e : r b = x := hr.left b x hx.symm
    rw [e]
    exact hg.left _ x (ha.left x b z hx.symm hz)
  · obtain ⟨b, hb⟩ := ha.target_right.2 (rightFactor _ y)
    have e : r' (s b) = y := hr'.left _ y (hs.right b y hb)
    exact (hg.right _ b (ha.right y z b hz hb)).trans (congrArg (rightFactor _) e)

/-! ### Operators -/

section TensorOperators

variable {H H' H'' K K' K'' L L' L'' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H'']
  [InnerProductSpace ℂ H''] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup K']
  [InnerProductSpace ℂ K'] [NormedAddCommGroup K''] [InnerProductSpace ℂ K'']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
  [NormedAddCommGroup L''] [InnerProductSpace ℂ L''] {u : L ≃ₗᵢ[ℂ] HilbertTensor H K}
  {u' : L' ≃ₗᵢ[ℂ] HilbertTensor H' K'} {u'' : L'' ≃ₗᵢ[ℂ] HilbertTensor H'' K''} {a : H →L[ℂ] H'}
  {b : K →L[ℂ] K'} {c : L →L[ℂ] L'}

/-- **The identifications turn a tensor product of operators into `a ⊗ b`,** on all vectors. -/
theorem isTensorOperator_iff :
    IsTensorOperator u u' a b c ↔ ∀ v, u' (c v) = HilbertTensor.map a b (u v) := by
  refine ⟨fun h v => ?_, fun h ξ η => ?_⟩
  · have e : ((u'.toContinuousLinearEquiv : L' →L[ℂ] HilbertTensor H' K') ∘L c ∘L
        (u.symm.toContinuousLinearEquiv : HilbertTensor H K →L[ℂ] L)) = HilbertTensor.map a b :=
      HilbertTensor.ext fun ξ η => (h ξ η).trans (HilbertTensor.map_tensorVector a b ξ η).symm
    exact (congrArg (fun w => u' (c w)) (u.symm_apply_apply v).symm).trans
      (congrArg (fun f => f (u v)) e)
  · rw [h, u.apply_symm_apply, HilbertTensor.map_tensorVector]

/-- The tensor product of two identities is the identity. -/
theorem isTensorOperator_id :
    IsTensorOperator u u (ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ K)
      (ContinuousLinearMap.id ℂ L) :=
  fun ξ η => u.apply_symm_apply (tensorVector ξ η)

/-- **A composite of tensor products is the tensor product of the composites.** -/
theorem isTensorOperator_comp {a' : H' →L[ℂ] H''} {b' : K' →L[ℂ] K''} {c' : L' →L[ℂ] L''}
    (h : IsTensorOperator u u' a b c) (h' : IsTensorOperator u' u'' a' b' c') :
    IsTensorOperator u u'' (a' ∘L a) (b' ∘L b) (c' ∘L c) := fun ξ η =>
  (congrArg (fun w => u'' (c' w)) ((u'.symm_apply_apply _).symm.trans
    (congrArg u'.symm (h ξ η)))).trans (h' (a ξ) (b η))

/-- **The adjoint of a tensor product is the tensor product of the adjoints.** -/
theorem isTensorOperator_adjoint [CompleteSpace H] [CompleteSpace H'] [CompleteSpace K]
    [CompleteSpace K'] [CompleteSpace L] [CompleteSpace L'] (h : IsTensorOperator u u' a b c) :
    IsTensorOperator u' u (ContinuousLinearMap.adjoint a) (ContinuousLinearMap.adjoint b)
      (ContinuousLinearMap.adjoint c) := by
  rw [isTensorOperator_iff] at h ⊢
  refine fun w => ext_inner_right ℂ fun v => ?_
  rw [← HilbertTensor.adjoint_map, ContinuousLinearMap.adjoint_inner_left,
    ← u.apply_symm_apply v, ← h, u.inner_map_map, u'.inner_map_map,
    ContinuousLinearMap.adjoint_inner_left]

/-- **The norm of a tensor product is the product of the norms.** -/
theorem norm_eq_of_isTensorOperator (h : IsTensorOperator u u' a b c) : ‖c‖ = ‖a‖ * ‖b‖ := by
  rw [isTensorOperator_iff] at h
  refine le_antisymm (c.opNorm_le_bound (by positivity) fun v => ?_) ?_
  · rw [← u'.norm_map, h, ← u.norm_map v]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (HilbertTensor.norm_map_le a b) (norm_nonneg _))
  · have key (ξ : H) (η : K) : ‖a ξ‖ * ‖b η‖ ≤ ‖c‖ * (‖ξ‖ * ‖η‖) := by
      have h1 := c.le_opNorm (u.symm (tensorVector ξ η))
      rwa [← u'.norm_map, h, u.apply_symm_apply, HilbertTensor.map_tensorVector, u.symm.norm_map,
        HilbertTensor.norm_tensorVector, HilbertTensor.norm_tensorVector] at h1
    have key' (η : K) : ‖a‖ * ‖b η‖ ≤ ‖c‖ * ‖η‖ := by
      have h1 := ((‖b η‖ : ℂ) • a).opNorm_le_bound (M := ‖c‖ * ‖η‖) (by positivity) fun ξ => by
        rw [smul_apply, norm_smul, Complex.norm_real, norm_norm]
        linarith [key ξ η]
      rw [norm_smul, Complex.norm_real, norm_norm] at h1
      linarith
    have h2 := ((‖a‖ : ℂ) • b).opNorm_le_bound (M := ‖c‖) (norm_nonneg c) fun η => by
      rw [smul_apply, norm_smul, Complex.norm_real, norm_norm]
      exact key' η
    rwa [norm_smul, Complex.norm_real, norm_norm] at h2

/-- **A nonzero tensor product determines its factors,** up to a scalar that can be moved from one
to the other. -/
theorem exists_smul_of_isTensorOperator (hc : c ≠ 0) {a' : H →L[ℂ] H'} {b' : K →L[ℂ] K'}
    (h : IsTensorOperator u u' a b c) (h' : IsTensorOperator u u' a' b' c) :
    ∃ z : ℂ, a = z • a' ∧ b' = z • b := by
  have e (ξ : H) (η : K) : tensorVector (a ξ) (b η) = tensorVector (a' ξ) (b' η) :=
    (h ξ η).symm.trans (h' ξ η)
  obtain ⟨ξ₀, η₀, h₀⟩ : ∃ ξ η, tensorVector (a ξ) (b η) ≠ 0 := by
    by_contra! h₀
    refine hc (ContinuousLinearMap.ext fun v => u'.injective ?_)
    have h1 : HilbertTensor.map a b = 0 := HilbertTensor.ext fun ξ η =>
      (HilbertTensor.map_tensorVector a b ξ η).trans (h₀ ξ η)
    rw [isTensorOperator_iff.1 h, h1]
    exact (map_zero u').symm
  have hb : b η₀ ≠ 0 := fun hb => h₀ (by
    rw [hb, ← norm_eq_zero, HilbertTensor.norm_tensorVector, norm_zero, mul_zero])
  have ha (ξ : H) : a ξ = (⟪b η₀, b' η₀⟫_ℂ / ⟪b η₀, b η₀⟫_ℂ) • a' ξ := ext_inner_left ℂ fun w => by
    have h1 := congrArg (fun v => ⟪tensorVector w (b η₀), v⟫_ℂ) (e ξ η₀)
    simp only [HilbertTensor.inner_tensorVector] at h1
    rw [inner_smul_right, div_mul_eq_mul_div, eq_div_iff (inner_self_ne_zero.2 hb), h1, mul_comm]
  refine ⟨_, ContinuousLinearMap.ext ha, ContinuousLinearMap.ext fun η => ?_⟩
  have hξ : a' ξ₀ ≠ 0 := fun h1 => h₀ (by
    rw [ha, h1, smul_zero, ← norm_eq_zero, HilbertTensor.norm_tensorVector, norm_zero, zero_mul])
  have h1 : HilbertTensor.tensorCLM (a' ξ₀)
      (b' η - (⟪b η₀, b' η₀⟫_ℂ / ⟪b η₀, b η₀⟫_ℂ) • b η) = 0 := by
    rw [map_sub, map_smul, HilbertTensor.tensorCLM_apply, HilbertTensor.tensorCLM_apply, ← e, ha,
      HilbertTensor.smul_tensorVector, sub_self]
  rw [HilbertTensor.tensorCLM_apply, ← norm_eq_zero, HilbertTensor.norm_tensorVector,
    mul_eq_zero_iff_left (norm_ne_zero_iff.2 hξ), norm_eq_zero, sub_eq_zero] at h1
  exact h1

/-- **Each factor counts:** on `ℂ² ⊗ ℂ²` the tensor product of the identity and the projection onto
an axis is not that of the projection and the identity, nor that of two identities. -/
theorem not_isTensorOperator_projection :
    let e : StandardForm.C2 := EuclideanSpace.single 0 1
    let p : StandardForm.C2 →L[ℂ] StandardForm.C2 := (innerSL ℂ e).smulRight e
    let i := LinearIsometryEquiv.refl ℂ (HilbertTensor StandardForm.C2 StandardForm.C2)
    ¬IsTensorOperator i i p 1 (HilbertTensor.map 1 p) ∧
      ¬IsTensorOperator i i 1 1 (HilbertTensor.map 1 p) := by
  intro e p i
  let e₁ : StandardForm.C2 := EuclideanSpace.single 1 1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg norm ((HilbertTensor.map_tensorVector 1 p e₁ e).symm.trans (h e₁ e))
    simp [p, e, e₁, EuclideanSpace.inner_single_left] at h1
  · have h1 := congrArg norm ((HilbertTensor.map_tensorVector 1 p e e₁).symm.trans (h e e₁))
    simp [p, e, e₁, EuclideanSpace.inner_single_left] at h1

end TensorOperators

section Operators

variable {H H' K K' L E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
  [CompleteSpace K'] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace H] [CompleteSpace H'] [CompleteSpace K] [CompleteSpace K'] in
/-- **The tensor product of two operators exists and is the only one.** -/
theorem existsUnique_isTensorOperator (a : H →L[ℂ] H') (b : K →L[ℂ] K') :
    ∃! c : HilbertTensor H K →L[ℂ] HilbertTensor H' K',
      IsTensorOperator (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) a b c :=
  ⟨HilbertTensor.map a b, fun ξ η => HilbertTensor.map_tensorVector a b ξ η,
    fun _ hc => HilbertTensor.ext fun ξ η =>
      (hc ξ η).trans (HilbertTensor.map_tensorVector a b ξ η).symm⟩

omit [CompleteSpace H] [CompleteSpace K] in
/-- The exchange of the two spaces is an exchange. -/
theorem isExchangeOperator_comm :
    IsExchangeOperator (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
      ((HilbertTensor.comm H K).toContinuousLinearEquiv :
        HilbertTensor H K →L[ℂ] HilbertTensor K H) :=
  fun ξ η => HilbertTensor.comm_tensorVector ξ η

omit [CompleteSpace H] [CompleteSpace K] in
/-- Only one operator exchanges the factors. -/
theorem isExchangeOperator_unique {c c' : HilbertTensor H K →L[ℂ] HilbertTensor K H}
    (h : IsExchangeOperator (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) c)
    (h' : IsExchangeOperator (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) c') :
    c = c' :=
  HilbertTensor.ext fun ξ η => (h ξ η).trans (h' ξ η).symm

/-- The identity of `ℂ² ⊗ ℂ²` exchanges nothing. -/
theorem not_isExchangeOperator_one :
    ¬IsExchangeOperator (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
      (1 : HilbertTensor StandardForm.C2 StandardForm.C2 →L[ℂ] _) := fun h => by
  let e₀ : StandardForm.C2 := EuclideanSpace.single 0 1
  let e₁ : StandardForm.C2 := EuclideanSpace.single 1 1
  have h' := congrArg (fun v => ⟪tensorVector e₀ e₁, v⟫_ℂ) (h e₀ e₁)
  simp [e₀, e₁, EuclideanSpace.inner_single_left] at h'

omit [CompleteSpace E] in
/-- **Three spaces can be reassociated in exactly one way;** not even a phase is free. -/
theorem existsUnique_isReassociationOperator :
    ∃! c : HilbertTensor (HilbertTensor H K) E →L[ℂ] HilbertTensor H (HilbertTensor K E),
      IsReassociationOperator (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
        (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _) c := by
  obtain ⟨e, he⟩ := HilbertTensor.exists_assoc H K E
  let a : HilbertTensor (HilbertTensor H K) E →L[ℂ] HilbertTensor H (HilbertTensor K E) :=
    e.toContinuousLinearEquiv
  exact ⟨a, fun ξ η ζ => he ξ η ζ, fun c hc => HilbertTensor.ext fun w ζ =>
    congrArg (fun f => f w) (HilbertTensor.ext (f := c ∘L HilbertTensor.tensorCLM.flip ζ)
      (g := a ∘L HilbertTensor.tensorCLM.flip ζ) fun ξ η => (hc ξ η ζ).trans (he ξ η ζ).symm)⟩

/-- **With `ℂ ⊗ ℂ` identified with `ℂ`, moving the brackets is the identity:** the product of
numbers is associative. -/
theorem isReassociationOperator_complex_iff {u : ℂ ≃ₗᵢ[ℂ] HilbertTensor ℂ ℂ}
    (hu : u 1 = tensorVector 1 1) {c : ℂ →L[ℂ] ℂ} :
    IsReassociationOperator u u u u c ↔ c = ContinuousLinearMap.id ℂ ℂ := by
  have h (x y : ℂ) : u.symm (tensorVector x y) = x * y := u.injective (by
    rw [u.apply_symm_apply, ← mul_one (x * y), ← smul_eq_mul, map_smul, hu, mul_smul,
      ← HilbertTensor.tensorVector_smul, ← HilbertTensor.smul_tensorVector, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one])
  refine ⟨fun hc => ContinuousLinearMap.ext_ring ?_, ?_⟩
  · have h1 := congrArg u.symm (hc 1 1 1)
    simpa only [h, u.symm_apply_apply, one_mul, ContinuousLinearMap.id_apply] using h1
  · rintro rfl ξ η ζ
    exact u.symm.injective (by
      rw [u.symm_apply_apply, h, h, h, h, ContinuousLinearMap.id_apply, mul_assoc])

/-- Operators on a triple product that agree on the vectors `(α ⊗ β) ⊗ γ` are equal. -/
theorem triple_ext {A B C E : Type} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C]
    [InnerProductSpace ℂ C] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : HilbertTensor (HilbertTensor A B) C →L[ℂ] E}
    (h : ∀ α β γ, f (tensorVector (tensorVector α β) γ) =
      g (tensorVector (tensorVector α β) γ)) : f = g :=
  HilbertTensor.ext fun v γ => DFunLike.congr_fun (HilbertTensor.ext
    (f := f ∘L HilbertTensor.tensorCLM.flip γ) (g := g ∘L HilbertTensor.tensorCLM.flip γ)
    fun α β => h α β γ) v

/-- **The pentagon:** the two ways to move the brackets of `((A ⊗ B) ⊗ C) ⊗ D` to the right
agree. -/
theorem pentagon_of_isReassociationOperator {A B C D : Type} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [NormedAddCommGroup C]
    [InnerProductSpace ℂ C] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {s : HilbertTensor (HilbertTensor A B) C →L[ℂ] HilbertTensor A (HilbertTensor B C)}
    {t : HilbertTensor (HilbertTensor B C) D →L[ℂ] HilbertTensor B (HilbertTensor C D)}
    {p : HilbertTensor (HilbertTensor (HilbertTensor A B) C) D →L[ℂ] _}
    {q : HilbertTensor (HilbertTensor A B) (HilbertTensor C D) →L[ℂ] _}
    {r : HilbertTensor (HilbertTensor A (HilbertTensor B C)) D →L[ℂ] _}
    (hs : IsReassociationOperator (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) s)
    (ht : IsReassociationOperator (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) t)
    (hp : IsReassociationOperator (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) p)
    (hq : IsReassociationOperator (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) q)
    (hr : IsReassociationOperator (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) r) :
    q ∘L p = HilbertTensor.map 1 t ∘L r ∘L HilbertTensor.map s 1 := by
  refine HilbertTensor.ext fun v δ => DFunLike.congr_fun (triple_ext (A := A) (B := B) (C := C)
    (f := (q ∘L p) ∘L HilbertTensor.tensorCLM.flip δ)
    (g := (HilbertTensor.map 1 t ∘L r ∘L HilbertTensor.map s 1) ∘L HilbertTensor.tensorCLM.flip δ)
    fun α β γ => ?_) v
  have h0 : p (tensorVector (tensorVector (tensorVector α β) γ) δ) =
    tensorVector (tensorVector α β) (tensorVector γ δ) := hp _ γ δ
  have h1 : s (tensorVector (tensorVector α β) γ) = tensorVector α (tensorVector β γ) := hs α β γ
  have h2 : r (tensorVector (tensorVector α (tensorVector β γ)) δ) =
    tensorVector α (tensorVector (tensorVector β γ) δ) := hr α _ δ
  have h3 : q (tensorVector (tensorVector α β) (tensorVector γ δ)) =
    tensorVector α (tensorVector β (tensorVector γ δ)) := hq α β _
  have h4 : t (tensorVector (tensorVector β γ) δ) = tensorVector β (tensorVector γ δ) := ht β γ δ
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    HilbertTensor.tensorCLM_apply, HilbertTensor.map_tensorVector, h0, h1, h2, h3, h4,
    one_apply_eq_self]

/-- The identity of a triple product of `ℂ²` is no reassociation of exchanged factors. -/
theorem not_isReassociationOperator_exchanged :
    ¬IsReassociationOperator (LinearIsometryEquiv.refl ℂ _) (HilbertTensor.comm _ _)
      (LinearIsometryEquiv.refl ℂ _) (LinearIsometryEquiv.refl ℂ _)
      (1 : HilbertTensor StandardForm.C2 (HilbertTensor StandardForm.C2 StandardForm.C2) →L[ℂ] _) :=
  fun h => by
  let e₀ : StandardForm.C2 := EuclideanSpace.single 0 1
  let e₁ : StandardForm.C2 := EuclideanSpace.single 1 1
  have h' : (1 : HilbertTensor StandardForm.C2
        (HilbertTensor StandardForm.C2 StandardForm.C2) →L[ℂ] _)
      ((HilbertTensor.comm StandardForm.C2
        (HilbertTensor StandardForm.C2 StandardForm.C2)).symm
          (tensorVector (tensorVector e₀ e₀) e₁)) =
        tensorVector e₀ (tensorVector e₀ e₁) := h e₀ e₀ e₁
  rw [show (HilbertTensor.comm StandardForm.C2
        (HilbertTensor StandardForm.C2 StandardForm.C2)).symm
      (tensorVector (tensorVector e₀ e₀) e₁) = tensorVector e₁ (tensorVector e₀ e₀) from
    (HilbertTensor.comm StandardForm.C2 (HilbertTensor StandardForm.C2 StandardForm.C2)).injective
      (by simp)] at h'
  have h'' := congrArg (fun v => ⟪tensorVector e₀ (tensorVector e₀ e₁), v⟫_ℂ) h'
  simp [e₀, e₁, EuclideanSpace.inner_single_left] at h''

/-- **A line can be removed.** -/
theorem exists_isRightUnitOperator :
    ∃ c : HilbertTensor H ℂ →L[ℂ] H,
      IsRightUnitOperator (LinearIsometryEquiv.refl ℂ _) (1 : ℂ) c := by
  have f : ∃ e : HilbertTensor H ℂ ≃ₗᵢ[ℂ] H, ∀ ξ c, e (tensorVector ξ c) = c • ξ :=
    HilbertTensor.exists_isometryEquiv (LinearMap.mk₂ ℂ (fun ξ c => c • ξ)
      (fun x x' c => smul_add c x x') (fun a x c => smul_comm c a x)
      (fun x c c' => add_smul c c' x) (fun a x c => smul_assoc a c x))
      (fun x x' c c' => by
        simp [inner_smul_left, inner_smul_right]; ring)
      (dense_univ.mono fun x _ => Submodule.subset_span ⟨(x, 1), one_smul ℂ x⟩)
  obtain ⟨e, he⟩ := f
  exact ⟨(e.toContinuousLinearEquiv : _ →L[ℂ] _), fun ξ => (he ξ 1).trans (one_smul ℂ ξ)⟩

/-- **The zero operator removes no line.** -/
theorem not_isRightUnitOperator_zero :
    ¬IsRightUnitOperator (LinearIsometryEquiv.refl ℂ (HilbertTensor ℂ ℂ)) (1 : ℂ)
      (0 : HilbertTensor ℂ ℂ →L[ℂ] ℂ) :=
  fun h => zero_ne_one (α := ℂ) (h 1)

omit [CompleteSpace H] in
/-- **Only one operator removes the line.** -/
theorem isRightUnitOperator_unique {c c' : HilbertTensor H ℂ →L[ℂ] H}
    (h : IsRightUnitOperator (LinearIsometryEquiv.refl ℂ _) (1 : ℂ) c)
    (h' : IsRightUnitOperator (LinearIsometryEquiv.refl ℂ _) (1 : ℂ) c') : c = c' :=
  HilbertTensor.ext fun ξ a => by
    rw [show tensorVector ξ a = a • tensorVector ξ (1 : ℂ) by
      rw [← HilbertTensor.tensorVector_smul, smul_eq_mul, mul_one], map_smul, map_smul]
    exact congrArg (a • ·) ((h ξ).trans (h' ξ).symm)

omit [CompleteSpace H] [CompleteSpace K] in
/-- **Removing a line carries `ξ ⊗ t o` to `t ξ`.** -/
theorem apply_of_isRightUnitOperator [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {u : L ≃ₗᵢ[ℂ] HilbertTensor H K} {o : K} {c : L →L[ℂ] H}
    (h : IsRightUnitOperator u o c) (ξ : H) (t : ℂ) :
    c (u.symm (tensorVector ξ (t • o))) = t • ξ := by
  rw [HilbertTensor.tensorVector_smul, map_smul, map_smul, h ξ]

omit [CompleteSpace K] in
/-- **The removal of a line spanned by a unit vector is unitary.** -/
theorem exists_unitary_of_isRightUnitOperator [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {u : L ≃ₗᵢ[ℂ] HilbertTensor H K} {o : K} (ho : ‖o‖ = 1) (hK : ∀ η : K, ∃ t : ℂ, t • o = η)
    {c : L →L[ℂ] H} (h : IsRightUnitOperator u o c) : ∃ e : L ≃ₗᵢ[ℂ] H, ∀ v, c v = e v := by
  have hoo : ⟪o, o⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ho]; simp
  obtain ⟨e, he⟩ : ∃ e : HilbertTensor H K ≃ₗᵢ[ℂ] H, ∀ ξ η, e (tensorVector ξ η) = ⟪o, η⟫_ℂ • ξ :=
    HilbertTensor.exists_isometryEquiv (LinearMap.mk₂ ℂ (fun ξ η => ⟪o, η⟫_ℂ • ξ)
      (fun x x' η => smul_add _ x x') (fun a x η => smul_comm _ a x)
      (fun x η η' => by rw [inner_add_right, add_smul])
      (fun a x η => by rw [inner_smul_right, mul_smul]))
      (fun x x' η η' => by
        obtain ⟨t, rfl⟩ := hK η
        obtain ⟨t', rfl⟩ := hK η'
        simp only [LinearMap.mk₂_apply, inner_smul_left, inner_smul_right, hoo, mul_one]
        ring)
      (dense_univ.mono fun x _ => Submodule.subset_span ⟨(x, o), by simp [ho]⟩)
  refine ⟨u.trans e, fun v => ?_⟩
  have key : c ∘L (u.symm.toContinuousLinearEquiv : HilbertTensor H K →L[ℂ] L) =
      (e.toContinuousLinearEquiv : HilbertTensor H K →L[ℂ] H) := HilbertTensor.ext fun ξ η => by
    obtain ⟨t, rfl⟩ := hK η
    refine (apply_of_isRightUnitOperator h ξ t).trans ((he ξ _).trans ?_).symm
    rw [inner_smul_right, hoo, mul_one]
  exact (congrArg c (u.symm_apply_apply v)).symm.trans (congrArg (fun f => f (u v)) key)

omit [CompleteSpace H] in
/-- **Two lines are removed at once or one after the other.** -/
theorem comp_of_isRightUnitOperator
    {s : HilbertTensor (HilbertTensor H ℂ) ℂ →L[ℂ] HilbertTensor H (HilbertTensor ℂ ℂ)}
    (hs : IsReassociationOperator (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) s)
    {r : HilbertTensor H ℂ →L[ℂ] H} (hr : IsRightUnitOperator (.refl ℂ _) (1 : ℂ) r)
    {r' : HilbertTensor (HilbertTensor H ℂ) ℂ →L[ℂ] HilbertTensor H ℂ}
    (hr' : IsRightUnitOperator (.refl ℂ _) (1 : ℂ) r')
    {t : HilbertTensor H (HilbertTensor ℂ ℂ) →L[ℂ] H}
    (ht : IsRightUnitOperator (.refl ℂ _) (tensorVector (1 : ℂ) (1 : ℂ)) t) : t ∘L s = r ∘L r' := by
  refine triple_ext fun ξ y z => ?_
  have h1 : s (tensorVector (tensorVector ξ y) z) = tensorVector ξ (tensorVector y z) := hs ξ y z
  have h2 : tensorVector y z = (z * y) • tensorVector (1 : ℂ) (1 : ℂ) := by
    rw [mul_smul, ← HilbertTensor.smul_tensorVector, ← HilbertTensor.tensorVector_smul, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
  have h3 : t (tensorVector ξ ((z * y) • tensorVector (1 : ℂ) (1 : ℂ))) = (z * y) • ξ :=
    apply_of_isRightUnitOperator ht ξ (z * y)
  have h4 : r' (tensorVector (tensorVector ξ y) (z • (1 : ℂ))) = z • tensorVector ξ y :=
    apply_of_isRightUnitOperator hr' _ z
  have h5 : r (tensorVector ξ (y • (1 : ℂ))) = y • ξ := apply_of_isRightUnitOperator hr ξ y
  rw [smul_eq_mul, mul_one] at h4 h5
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2, h3, h4, map_smul, h5,
    mul_smul]

omit [CompleteSpace H] [CompleteSpace K] in
/-- **The triangle identity:** removing the line from `(H ⊗ ℂ) ⊗ K` is moving the brackets and then
removing it from `H ⊗ (ℂ ⊗ K)`, on the left of `K`. -/
theorem triangle_of_isRightUnitOperator
    {s : HilbertTensor (HilbertTensor H ℂ) K →L[ℂ] HilbertTensor H (HilbertTensor ℂ K)}
    (hs : IsReassociationOperator (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) (.refl ℂ _) s)
    {r : HilbertTensor H ℂ →L[ℂ] H} (hr : IsRightUnitOperator (.refl ℂ _) (1 : ℂ) r)
    {x : HilbertTensor ℂ K →L[ℂ] HilbertTensor K ℂ}
    (hx : IsExchangeOperator (.refl ℂ _) (.refl ℂ _) x)
    {r' : HilbertTensor K ℂ →L[ℂ] K} (hr' : IsRightUnitOperator (.refl ℂ _) (1 : ℂ) r') :
    HilbertTensor.map 1 (r' ∘L x) ∘L s = HilbertTensor.map r 1 := by
  refine triple_ext fun ξ z η => ?_
  have h1 : s (tensorVector (tensorVector ξ z) η) = tensorVector ξ (tensorVector z η) := hs ξ z η
  have h2 : x (tensorVector z η) = tensorVector η z := hx z η
  have h3 : r' (tensorVector η (z • (1 : ℂ))) = z • η := apply_of_isRightUnitOperator hr' η z
  have h4 : r (tensorVector ξ (z • (1 : ℂ))) = z • ξ := apply_of_isRightUnitOperator hr ξ z
  rw [smul_eq_mul, mul_one] at h3 h4
  rw [ContinuousLinearMap.comp_apply, h1, HilbertTensor.map_tensorVector,
    HilbertTensor.map_tensorVector, ContinuousLinearMap.comp_apply, h2, h3, h4, one_apply_eq_self,
    one_apply_eq_self, HilbertTensor.smul_tensorVector, HilbertTensor.tensorVector_smul]

/-- **The tensor product of operators is that of intertwiners.** -/
theorem isTensorHom_iff {A A' B B' P Q : Net} {D E : BicolouredNet A B}
    {D' E' : BicolouredNet A' B'} {F G : BicolouredNet P Q} {X X' : Sector D E}
    {Y Y' : Sector D' E'} {Z Z' : Sector F G}
    (U : Z.space ≃ₗᵢ[ℂ] HilbertTensor X.space Y.space)
    (U' : Z'.space ≃ₗᵢ[ℂ] HilbertTensor X'.space Y'.space)
    (a : Sector.Hom X X') (b : Sector.Hom Y Y') (c : Sector.Hom Z Z') :
    Sector.IsTensorHom U U' a b c ↔ IsTensorOperator U U' a.toCLM b.toCLM c.toCLM :=
  Iff.rfl

end Operators

end FieldTheoryResults.ConformalNets.TensorTests

end
