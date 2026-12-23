import Canon.Lemmas.CategoryTheory.GeneralLinearLine
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The pairing of the rational line and the group algebra of the group with two elements

Computations for the orthogonal group scheme of the unit object `ℚ` of the finite-dimensional
rational vector spaces:

* the isomorphism `B : ℚ ≅ ℚ*` with `B 1 = id`, whose pairing `b = ev ∘ (B ⊗ id)` is the
  product of `ℚ`, a symmetric pairing; no isomorphism `ℚ ≅ ℚ*` is skew-symmetric;
* the action of a matrix of coordinates `x` on `1` is `1 ⊗ x (id ⊗ 1)`, so that the pairing of
  two actions compares the product of the values at `id ⊗ 1` with `1`;
* the group algebra `ℚ[ℤ/2]`: homomorphisms of algebras out of it are the elements of
  square `1`;
* a commutative Hopf algebra over `ℚ` is a Hopf algebra of the category of rational vector
  spaces; the generator of `ℚ[ℤ/2]` is a group-like element fixed by the antipode;
* the product of two copies of a matrix of coordinates of the line, and the identity matrix,
  at `id ⊗ 1`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

namespace CategoryTheory.IsometryLine

open GeneralLinearLine

/-- The linear form on `ℚ` that a morphism from the line to its dual assigns to a scalar. -/
def dualApply (B : line ⟶ lineᘁ) (s : ℚ) : Module.Dual ℚ ℚ :=
  (vecι.map B).hom s

/-- The pairing `ev ∘ (B ⊗ id)` of a morphism `B` from the line to its dual is
`s ⊗ t ↦ B s t`. -/
theorem pairing_apply (B : line ⟶ lineᘁ) (s t : ℚ) :
    (vecι.map (B ▷ line ≫ ε_ line lineᘁ)).hom (s ⊗ₜ[ℚ] t) = dualApply B s t := by
  change contractLeft ℚ ℚ (dualApply B s ⊗ₜ[ℚ] t) = _
  rw [contractLeft_apply]

/-- The isomorphism from the line to its dual that sends `1` to the identity. -/
def lineDualIso : line ≅ lineᘁ :=
  ObjectProperty.isoMk _ (LinearEquiv.toModuleIso (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).symm)

theorem dualApply_lineDualIso (s t : ℚ) : dualApply lineDualIso.hom s t = s * t := by
  change t • s = s * t
  rw [smul_eq_mul, mul_comm]

/-- The pairing of the isomorphism `1 ↦ id` from the line to its dual is the product. -/
theorem pairing_lineDualIso_apply (s t : ℚ) :
    (vecι.map (lineDualIso.hom ▷ line ≫ ε_ line lineᘁ)).hom (s ⊗ₜ[ℚ] t) = s * t :=
  (pairing_apply _ s t).trans (dualApply_lineDualIso s t)

/-- A morphism out of the tensor square of the line in the finite-dimensional rational vector
spaces is determined by its value at `1 ⊗ 1`. -/
theorem hom_ext_line_tensor {M : FGModuleCat.{0} ℚ} {f g : line ⊗ line ⟶ M}
    (h : (vecι.map f).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (vecι.map g).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) :
    f = g :=
  vecι.map_injective
    (ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring h))))

/-- The pairing of the isomorphism `1 ↦ id` from the line to its dual is symmetric. -/
theorem braiding_pairing_lineDualIso :
    (β_ line line).hom ≫ lineDualIso.hom ▷ line ≫ ε_ line lineᘁ =
      lineDualIso.hom ▷ line ≫ ε_ line lineᘁ :=
  hom_ext_line_tensor rfl

/-- No isomorphism from the line to its dual has a skew-symmetric pairing. -/
theorem braiding_pairing_ne_neg (B : line ≅ lineᘁ) :
    (β_ line line).hom ≫ B.hom ▷ line ≫ ε_ line lineᘁ ≠ -(B.hom ▷ line ≫ ε_ line lineᘁ) := by
  intro h
  have h1 : (vecι.map (B.hom ▷ line ≫ ε_ line lineᘁ)).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      -(vecι.map (B.hom ▷ line ≫ ε_ line lineᘁ)).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) :=
    congrArg (fun f : line ⊗ line ⟶ 𝟙_ (FGModuleCat.{0} ℚ) =>
      (vecι.map f).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h
  rw [pairing_apply] at h1
  have h2 : (dualApply B.hom 1 1 : ℚ) = -(dualApply B.hom 1 1 : ℚ) := h1
  have h3 : dualApply B.hom 1 = 0 := LinearMap.ext_ring (self_eq_neg.mp h2)
  have h4 : (vecι.map B.inv).hom (dualApply B.hom 1) = (1 : ℚ) :=
    congrArg (fun f : line ⟶ line => (vecι.map f).hom (1 : ℚ)) B.hom_inv_id
  have h5 := congrArg (fun φ : Module.Dual ℚ ℚ => (vecι.map B.inv).hom φ) h3
  exact (zero_ne_one : (0 : ℚ) ≠ 1) ((map_zero (vecι.map B.inv).hom).symm.trans (h5.symm.trans h4))

/-- The action on `1` of a morphism `x` out of `ℚ* ⊗ ℚ`: the coevaluation of the line in front
of `1`, then `x` on the last two factors, is `1 ⊗ x (id ⊗ 1)`. -/
theorem action_apply (R : CommMon (ModuleCat.{0} ℚ)) (x : vecι.obj (lineᘁ ⊗ line) ⟶ R.X) :
    (vecι.map ((λ_ line).inv ≫ η_ line lineᘁ ▷ line ≫ (α_ line lineᘁ line).hom) ≫
      Functor.OplaxMonoidal.δ vecι line (lineᘁ ⊗ line) ≫ vecι.obj line ◁ x).hom (1 : ℚ) =
      (1 : ℚ) ⊗ₜ[ℚ] x.hom idTmulOne := by
  change (vecι.obj line ◁ x).hom ((TensorProduct.assoc ℚ ℚ (Module.Dual ℚ ℚ) ℚ)
    (LinearMap.rTensor ℚ (coevaluation ℚ ℚ) ((TensorProduct.lid ℚ ℚ).symm (1 : ℚ)))) = _
  rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, coevaluation_self,
    TensorProduct.assoc_tmul]
  rfl

/-- A morphism out of `ℚ ⊗ ℚ` is determined by its value at `1 ⊗ 1`. -/
theorem hom_ext_tensor {M : ModuleCat.{0} ℚ} {f g : vecι.obj line ⊗ vecι.obj line ⟶ M}
    (h : f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = g.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring h)))

/-- The value at `1 ⊗ 1` of a pairing of the line. -/
def pairingValue (b : line ⊗ line ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) : ℚ :=
  (vecι.map b).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))

/-- Two morphisms `ρ₁`, `ρ₂ : ℚ ⟶ ℚ ⊗ R` with `ρᵢ 1 = 1 ⊗ rᵢ`, followed by a pairing `b` of the
two copies of `ℚ` and by the product of the two copies of `R`, send `1 ⊗ 1` to the product
`r₁ * r₂` scaled by `b (1 ⊗ 1)`. -/
theorem pairing_mul_apply (R : CommMon (ModuleCat.{0} ℚ)) (b : line ⊗ line ⟶ 𝟙_ (FGModuleCat.{0} ℚ))
    (ρ₁ ρ₂ : vecι.obj line ⟶ vecι.obj line ⊗ R.X) (r₁ r₂ : R.X)
    (h₁ : ρ₁.hom (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] r₁) (h₂ : ρ₂.hom (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] r₂) :
    ((ρ₁ ⊗ₘ ρ₂) ≫ tensorμ (vecι.obj line) R.X (vecι.obj line) R.X ≫
      ((Functor.LaxMonoidal.μ vecι line line ≫ vecι.map b ≫ Functor.OplaxMonoidal.η vecι) ⊗ₘ
        μ[R.X]) ≫ (λ_ R.X).hom).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = pairingValue b • (r₁ * r₂) := by
  change (λ_ R.X).hom.hom (((Functor.LaxMonoidal.μ vecι line line ≫ vecι.map b ≫
      Functor.OplaxMonoidal.η vecι) ⊗ₘ μ[R.X]).hom
    ((tensorμ (vecι.obj line) R.X (vecι.obj line) R.X).hom
      (ρ₁.hom (1 : ℚ) ⊗ₜ[ℚ] ρ₂.hom (1 : ℚ)))) = _
  rw [h₁, h₂]
  rfl

/-- A pairing `b` of the line followed by the unit of a commutative algebra sends `1 ⊗ 1` to
`1` scaled by `b (1 ⊗ 1)`. -/
theorem pairing_unit_apply (R : CommMon (ModuleCat.{0} ℚ))
    (b : line ⊗ line ⟶ 𝟙_ (FGModuleCat.{0} ℚ)) :
    (Functor.LaxMonoidal.μ vecι line line ≫ vecι.map b ≫ Functor.OplaxMonoidal.η vecι ≫
      η[R.X]).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = pairingValue b • (1 : R.X) := by
  change η[R.X].hom (pairingValue b) = pairingValue b • η[R.X].hom (1 : ℚ)
  rw [← map_smul, smul_eq_mul, mul_one]

theorem pairingValue_lineDualIso : pairingValue (lineDualIso.hom ▷ line ≫ ε_ line lineᘁ) = 1 :=
  (pairing_lineDualIso_apply 1 1).trans (mul_one (1 : ℚ))

/-- If two morphisms `ρ₁`, `ρ₂ : ℚ ⟶ ℚ ⊗ R` with `ρᵢ 1 = 1 ⊗ rᵢ`, followed by the pairing
`s ⊗ t ↦ s * t` of the two copies of `ℚ` and by the product of the two copies of `R`, give the
pairing followed by the unit of `R`, then `r₁ * r₂ = 1`. -/
theorem mul_eq_one_of_pairing_eq (R : CommMon (ModuleCat.{0} ℚ))
    (ρ₁ ρ₂ : vecι.obj line ⟶ vecι.obj line ⊗ R.X) (r₁ r₂ : R.X)
    (h₁ : ρ₁.hom (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] r₁) (h₂ : ρ₂.hom (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] r₂)
    (h : (ρ₁ ⊗ₘ ρ₂) ≫ tensorμ (vecι.obj line) R.X (vecι.obj line) R.X ≫
        ((Functor.LaxMonoidal.μ vecι line line ≫
          vecι.map (lineDualIso.hom ▷ line ≫ ε_ line lineᘁ) ≫
          Functor.OplaxMonoidal.η vecι) ⊗ₘ μ[R.X]) ≫ (λ_ R.X).hom =
      Functor.LaxMonoidal.μ vecι line line ≫
        vecι.map (lineDualIso.hom ▷ line ≫ ε_ line lineᘁ) ≫
        Functor.OplaxMonoidal.η vecι ≫ η[R.X]) : r₁ * r₂ = 1 := by
  have hl := pairing_mul_apply R (lineDualIso.hom ▷ line ≫ ε_ line lineᘁ) ρ₁ ρ₂ r₁ r₂ h₁ h₂
  have hr := pairing_unit_apply R (lineDualIso.hom ▷ line ≫ ε_ line lineᘁ)
  rw [pairingValue_lineDualIso, one_smul] at hl hr
  exact hl.symm.trans ((congrArg (fun f => f.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) h).trans hr)

/-- The generator `s` of the group algebra `ℚ[ℤ/2]` of the group with two elements. -/
def signGen : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

theorem signGen_mul_signGen : signGen * signGen = 1 := by
  rw [signGen, MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.one_def]
  rfl

theorem signGen_ne_one : signGen ≠ 1 := fun h =>
  absurd (MonoidAlgebra.of_injective (R := ℚ) (a₁ := Multiplicative.ofAdd (1 : ZMod 2))
    (a₂ := 1) h) (by decide)

theorem sign_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g
  decide

/-- The homomorphism from the group with two elements to a monoid that sends the generator to
an element `r` of square `1`. -/
def signHom {M : Type} [Monoid M] (r : M) (h : r * r = 1) : Multiplicative (ZMod 2) →* M where
  toFun g := if g = 1 then 1 else r
  map_one' := if_pos rfl
  map_mul' a b := by
    have h1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases sign_cases a with rfl | rfl <;> rcases sign_cases b with rfl | rfl <;>
      simp [h, h1, h2]

/-- The homomorphism of algebras from `ℚ[ℤ/2]` to a commutative algebra that sends the
generator to an element `r` of square `1`. -/
def signLift (B : CommMon (ModuleCat.{0} ℚ)) (r : B.X) (h : r * r = 1) :
    MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] B.X :=
  MonoidAlgebra.lift ℚ B.X (Multiplicative (ZMod 2)) (signHom r h)

theorem signLift_signGen (B : CommMon (ModuleCat.{0} ℚ)) (r : B.X) (h : r * r = 1) :
    signLift B r h signGen = r := by
  rw [signLift, signGen, MonoidAlgebra.lift_single, one_smul]
  exact if_neg (t := (1 : B.X)) (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)

/-- A homomorphism of algebras out of `ℚ[ℤ/2]` is determined by its value at the generator. -/
theorem sign_algHom_ext {A : Type} [Semiring A] [Algebra ℚ A]
    {f g : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₐ[ℚ] A} (h : f signGen = g signGen) :
    f = g :=
  (MonoidAlgebra.lift ℚ A (Multiplicative (ZMod 2))).symm.injective (MonoidHom.ext fun m => by
    rcases sign_cases m with rfl | rfl
    · exact (map_one _).trans (map_one _).symm
    · exact h)

/-- A morphism of commutative algebras out of `ℚ[ℤ/2]` is determined by its value at the
generator. -/
theorem sign_hom_ext {B : CommMon (ModuleCat.{0} ℚ)}
    {g g' : ofAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ⟶ B}
    (h : g.hom.hom.hom signGen = g'.hom.hom.hom signGen) : g = g' :=
  hom_ext_of_algHomOfHom (sign_algHom_ext h)

/-- A linear map out of `ℚ[ℤ/2]` is determined by its values at `1` and at the generator. -/
theorem sign_linearMap_ext {N : Type} [AddCommGroup N] [Module ℚ N]
    {f g : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] N} (h1 : f 1 = g 1)
    (hs : f signGen = g signGen) : f = g :=
  MonoidAlgebra.lhom_ext' fun a => LinearMap.ext_ring (by
    rcases sign_cases a with rfl | rfl
    · exact h1
    · exact hs)

open LaurentPolynomial in
/-- The homomorphism from the Laurent polynomials to the group algebra `ℚ[ℤ/2]` that sends `T`
to the generator. -/
def laurentToSign : ℚ[T;T⁻¹] →ₐ[ℚ] MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
  AddMonoidAlgebra.lift ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℤ
    ((Units.coeHom (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).comp
      (zpowersHom (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))ˣ
        ⟨signGen, signGen, signGen_mul_signGen, signGen_mul_signGen⟩))

open LaurentPolynomial in
theorem laurentToSign_T : laurentToSign (T 1) = signGen := by
  rw [laurentToSign, T, AddMonoidAlgebra.lift_single, one_smul]
  simp

section Hopf

variable (A : Type) [CommRing A] [HopfAlgebra ℚ A]

/-- The product of the algebra `A ⊗ A`: the two products of `A` after the exchange of the two
middle factors of `(A ⊗ A) ⊗ (A ⊗ A)`. -/
theorem map_mul'_tensorTensorTensorComm (x y : A ⊗[ℚ] A) :
    TensorProduct.map (LinearMap.mul' ℚ A) (LinearMap.mul' ℚ A)
      (TensorProduct.tensorTensorTensorComm ℚ A A A A (x ⊗ₜ y)) = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [TensorProduct.add_tmul, add_mul, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [TensorProduct.tmul_add, mul_add, hy, hy']
    | tmul c d => simp

/-- The coalgebra of a commutative Hopf algebra `A` over `ℚ` as a coalgebra of the category of
rational vector spaces. -/
abbrev comonObjOfHopfAlgebra : ComonObj (ofAlgebra A).X where
  counit := ModuleCat.ofHom Coalgebra.counit
  comul := ModuleCat.ofHom Coalgebra.comul
  counit_comul := ModuleCat.hom_ext <| by simpa using! Coalgebra.rTensor_counit_comp_comul
  comul_counit := ModuleCat.hom_ext <| by simpa using! Coalgebra.lTensor_counit_comp_comul
  comul_assoc := ModuleCat.hom_ext Coalgebra.coassoc.symm

/-- The bialgebra of a commutative Hopf algebra `A` over `ℚ` as a bialgebra of the category of
rational vector spaces, on the commutative algebra `ofAlgebra A`. -/
abbrev bimonObjOfHopfAlgebra : BimonObj (ofAlgebra A).X :=
  { (ofAlgebra A).mon, comonObjOfHopfAlgebra A with
    mul_comul := by
      rw [ModuleCat.MonoidalCategory.tensorμ_eq_tensorTensorTensorComm]
      refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
      change Coalgebra.comul (a * b) =
        TensorProduct.map (LinearMap.mul' ℚ A) (LinearMap.mul' ℚ A)
          (TensorProduct.tensorTensorTensorComm ℚ A A A A
            (Coalgebra.comul a ⊗ₜ Coalgebra.comul b))
      rw [map_mul'_tensorTensorTensorComm, Bialgebra.comul_mul]
    one_comul := by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change Coalgebra.comul (algebraMap ℚ A 1) = algebraMap ℚ A 1 ⊗ₜ algebraMap ℚ A 1
      simp [Algebra.TensorProduct.one_def]
    mul_counit := by
      refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
      change Coalgebra.counit (a * b) = Coalgebra.counit (R := ℚ) a * Coalgebra.counit b
      exact Bialgebra.counit_mul a b
    one_counit := by
      refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      change Coalgebra.counit (algebraMap ℚ A 1) = (1 : ℚ)
      simp }

/-- A commutative Hopf algebra `A` over `ℚ` as a Hopf algebra of the category of rational
vector spaces, on the commutative algebra `ofAlgebra A`: the comultiplication, the counit and
the antipode of `A`. -/
abbrev hopfObjOfHopfAlgebra : HopfObj (ofAlgebra A).X :=
  { bimonObjOfHopfAlgebra A with
    antipode := ModuleCat.ofHom (HopfAlgebra.antipode ℚ)
    antipode_left := ModuleCat.hom_ext HopfAlgebra.mul_antipode_rTensor_comul
    antipode_right := ModuleCat.hom_ext HopfAlgebra.mul_antipode_lTensor_comul }

/-- The algebra of the Hopf algebra `hopfObjOfHopfAlgebra A` is `ofAlgebra A`. -/
theorem toMonObj_hopfObjOfHopfAlgebra :
    (hopfObjOfHopfAlgebra A).toMonObj = (ofAlgebra A).mon :=
  rfl

end Hopf

/-- The generator of `ℚ[ℤ/2]` is a group-like element. -/
theorem comul_signGen :
    (hopfObjOfHopfAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).comul.hom signGen =
      signGen ⊗ₜ[ℚ] signGen := by
  change Coalgebra.comul (R := ℚ) signGen = _
  rw [signGen, MonoidAlgebra.comul_single]
  simp

theorem counit_signGen :
    (hopfObjOfHopfAlgebra (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).counit.hom signGen =
      (1 : ℚ) := by
  change Coalgebra.counit (R := ℚ) signGen = _
  rw [signGen, MonoidAlgebra.counit_single]
  simp

/-- The product of two matrices of coordinates of the line, at `id ⊗ 1`: the tensor product
of their values at `id ⊗ 1`. -/
theorem comul_tensor_apply {M N : ModuleCat.{0} ℚ} (x : vecι.obj (lineᘁ ⊗ line) ⟶ M)
    (z : vecι.obj (lineᘁ ⊗ line) ⟶ N) :
    (vecι.map (glComul line) ≫ Functor.OplaxMonoidal.δ vecι _ _ ≫ (x ⊗ₘ z)).hom idTmulOne =
      x.hom idTmulOne ⊗ₜ[ℚ] z.hom idTmulOne := by
  change (x ⊗ₘ z).hom ((vecι.map (glComul line)).hom idTmulOne) = _
  rw [map_glComul_line]
  rfl

/-- The identity matrix of the line has the value `1` at `id ⊗ 1`. -/
theorem evaluation_apply :
    (vecι.map (ε_ line lineᘁ) ≫ Functor.OplaxMonoidal.η vecι).hom idTmulOne = (1 : ℚ) := by
  change contractLeft ℚ ℚ idTmulOne = 1
  rw [idTmulOne, contractLeft_apply, LinearMap.id_apply]

end CategoryTheory.IsometryLine
