/-
Tests for the structure maps on the value of a two-dimensional theory on the circle.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.Bordism.StateSumTQFT
import Canon.Lemmas.CategoryTheory.InducedAlgebra
import Canon.Lemmas.Frobenius.CharacterIdempotent
import Canon.Lemmas.Frobenius.GroupAlgebraCenter
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Frobenius.ScaledGroupAlgebra
import Canon.Lemmas.Frobenius.TruncatedPolynomial

/-!
# Tests for the structure maps on `Z(S¹)`

* The four maps do not depend on the models picked: two standard pairs of pants, and two standard
  discs, have the same class in the bordism category.
* For all two-dimensional theories, the component at the circle of a morphism of theories
  commutes with the product, the unit, the coproduct and the counit.
* In every two-dimensional theory the product is associative and commutative with the unit as
  a unit on both sides, the coproduct is coassociative and cocommutative with the counit as a
  counit on both sides, the two Frobenius laws `Δ (a b) = (μ ⊗ id) (a ⊗ Δ b)` and
  `Δ (a b) = (id ⊗ μ) (Δ a ⊗ b)` hold, the coproduct of the unit is a copairing for the pairing
  `ε (a b)`, `(ε μ ⊗ id) (a ⊗ Δ (η 1)) = a = (id ⊗ ε μ) (Δ (η 1) ⊗ a)`, and so this pairing is
  non-degenerate: the images of the relations between the disc, the pair of pants and their
  reverses in the bordism category.  Gluing a handle onto the cylinder multiplies by the handle
  element `α = μ (Δ (η 1))`, the image of the torus with one outgoing circle: `μ (Δ a) = a α`.
* The example is the colouring theory with a finite set `κ` of colours
  (`BordismB.colouringTQFT k κ 1`): its value on a closed one-manifold is the module of functions
  on the colourings of the manifold, and a colouring of the circle is a colour.  There the
  product is the pointwise product of functions, the unit is the constant function `1`, the
  counit is the sum of the values and the coproduct sends the indicator function of a colouring
  to its tensor square.  So the product is associative, commutative and unital, the counit of the
  unit is the number of colours, and the product of the coproduct of an indicator function is
  that function.
* The second example is the state sum theory of a commutative Frobenius algebra `A`
  (`BordismB.stateSumTQFT G k A`), whose value on the circle is `A`: there the product, the unit,
  the coproduct and the counit on the circle are those of `A`.  For the dual numbers
  `k[X]/(X²)` with `ε (1) = 0`, `ε (X) = 1`, `Δ (1) = 1 ⊗ X + X ⊗ 1` and `Δ (X) = X ⊗ X` this
  is a theory in which the product of the coproduct of `1` is `2 X`: gluing a handle onto a
  surface changes its image.  In the state sum theory of `A` the closed surface of genus `g`, a
  disc followed by `g` handles and a reversed disc, has the value `ε (α ^ g)`, where `α = μ (Δ 1)`
  is the handle element of `A`; for the dual numbers this is `0` for the sphere, `2` for the
  torus and `0` for every genus `g ≥ 2`.
* The third example has arbitrary weights: for a family `θ` of units of `k` indexed by a finite
  set `ι`, the state sum theory of the algebra `ι → k` of functions on `ι`, a product of copies
  of `k` (so a semisimple algebra when `k` is a field), with the counit `a ↦ ∑ i, θ i * a i`.
  There the product and the unit are the pointwise ones, the counit of the indicator function
  `e i` is `θ i`, its coproduct is `θ i⁻¹ • (e i ⊗ e i)`, and the product of the coproduct of
  `1` is the function `i ↦ θ i⁻¹`.
* The fourth example is the group algebra `k[G]` of a finite commutative group `G`, the functions
  on `G` under convolution, with the coefficient of the identity as counit.  There the unit is
  the delta function at the identity, the pairing `ε (g h)` of two group elements is `1` if
  `g = h⁻¹` and `0` otherwise, the coproduct of a group element `g` is `∑ h, g h ⊗ h⁻¹`, the
  product of the coproduct of `1` is the order of `G` times `1`, and the closed surface of genus
  `g` has the value `|G| ^ g`.
* The fifth example is the group algebra `k[G]` of a finite commutative group whose order is
  invertible in `k`, with the coefficient of the identity divided by the order of `G` as
  counit, the normalisation of gauge theory with a finite group.  There the counit of the
  unit is `1 / |G|`, the coproduct of a group element `g` is `|G| • ∑ h, g h ⊗ h⁻¹`, the
  product of the coproduct of `1` is `|G|² • 1`, for every character `χ` of `G` the element
  `|G|⁻¹ • ∑ g, χ g • g` is an idempotent with counit `1 / |G|²`, and the closed surface of
  genus `n` has the value `|G| ^ (2 n) / |G|`.
* The sixth example is the truncated polynomial algebra `k[X]/(X³)` with `ε (1) = ε (X) = 0` and
  `ε (X²) = -1`.  There `Δ (1) = -1 ⊗ X² - X ⊗ X - X² ⊗ 1`, `Δ (X) = -X ⊗ X² - X² ⊗ X` and
  `Δ (X²) = -X² ⊗ X²`, the product of the coproduct of `1` is `-3 X²`, and the closed surfaces
  have the values `0` for the sphere, `3` for the torus and `0` for every genus `g ≥ 2`.
* The seventh example is gauge theory with an arbitrary finite group `G` whose order is
  invertible in `k`: the state sum theory of the centre of the group algebra `k[G]`, the class
  functions on `G` under convolution, with the coefficient of the identity divided by the
  order of `G` as counit.  There the unit is the delta function at the identity, the counit of
  the unit is `1 / |G|`, the closed surface of genus one has the value the number of conjugacy
  classes of `G`, and for every character `χ` of `G` the element `|G|⁻¹ • ∑ g, χ g • g` is an
  idempotent with counit `1 / |G|²`.  Over an algebraically closed field, for every irreducible
  representation of `G` on a finite-dimensional space `V` with character `χ`, the class function
  `(dim V / |G|) χ` is an idempotent with counit `(dim V)² / |G|²`.
-/

namespace BordismB.CircleAlgebraSanity

open scoped TensorProduct

open CategoryTheory MonoidalCategory TQFT Colouring

universe u

/-! ### Morphisms of theories -/

/-- The component at the circle of a morphism of theories preserves the product. -/
theorem app_circle_comp_circleMul {k : Type u} [CommRing k] {Z Z' : TQFT 1 (ModuleCat.{u} k)}
    (f : Z ⟶ Z') :
    (f.hom.hom.app circle).hom ∘ₗ circleMul Z =
      circleMul Z' ∘ₗ TensorProduct.map (f.hom.hom.app circle).hom
        (f.hom.hom.app circle).hom :=
  have _ := f.hom.isMonoidal
  NatTrans.IsMonoidal.app_comp_inducedMul f.hom.hom (Hom.mk pants)

/-- The component at the circle of a morphism of theories preserves the unit. -/
theorem app_circle_comp_circleUnit {k : Type u} [CommRing k] {Z Z' : TQFT 1 (ModuleCat.{u} k)}
    (f : Z ⟶ Z') :
    (f.hom.hom.app circle).hom ∘ₗ circleUnit Z = circleUnit Z' :=
  have _ := f.hom.isMonoidal
  NatTrans.IsMonoidal.app_comp_inducedUnit f.hom.hom (Hom.mk disc)

/-- The component at the circle of a morphism of theories preserves the coproduct. -/
theorem circleComul_comp_app_circle {k : Type u} [CommRing k] {Z Z' : TQFT 1 (ModuleCat.{u} k)}
    (f : Z ⟶ Z') :
    circleComul Z' ∘ₗ (f.hom.hom.app circle).hom =
      TensorProduct.map (f.hom.hom.app circle).hom (f.hom.hom.app circle).hom ∘ₗ
        circleComul Z :=
  let τ : Z.toFunctor ⟶ Z'.toFunctor := f.hom.hom
  have _ : NatTrans.IsMonoidal τ := f.hom.isMonoidal
  NatTrans.IsMonoidal.inducedComul_comp_app τ (Hom.mk copants)

/-- The component at the circle of a morphism of theories preserves the counit. -/
theorem circleCounit_comp_app_circle {k : Type u} [CommRing k]
    {Z Z' : TQFT 1 (ModuleCat.{u} k)} (f : Z ⟶ Z') :
    circleCounit Z' ∘ₗ (f.hom.hom.app circle).hom = circleCounit Z :=
  let τ : Z.toFunctor ⟶ Z'.toFunctor := f.hom.hom
  have _ : NatTrans.IsMonoidal τ := f.hom.isMonoidal
  NatTrans.IsMonoidal.inducedCounit_comp_app τ (Hom.mk cap)

/-! ### Independence of the models

`BordismB.pants`, `BordismB.disc` and their reverses are picked among the bordisms with the
standard planar models.  All bordisms with such a model have the same class, so the four maps are
the images of the class of any one of them. -/

/-- Any two standard pairs of pants are the same morphism of the bordism category. -/
theorem mk_eq_mk_of_isStandardPants {W W' : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ} (h : IsStandardPants W ι)
    (h' : IsStandardPants W' ι') :
    (Hom.mk W : circle ⊗ circle ⟶ circle) = Hom.mk W' :=
  (Hom.mk_eq_mk h.equiv_pants).trans (Hom.mk_eq_mk h'.equiv_pants).symm

/-- Any two standard discs are the same morphism of the bordism category. -/
theorem mk_eq_mk_of_isStandardDisc {W W' : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ} (h : IsStandardDisc W ι)
    (h' : IsStandardDisc W' ι') :
    (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) = Hom.mk W' :=
  (Hom.mk_eq_mk h.equiv_disc).trans (Hom.mk_eq_mk h'.equiv_disc).symm

/-- The product is the image of the class of any standard pair of pants, whichever one is
picked. -/
theorem circleMul_eq_of_isStandardPants {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) :
    circleMul Z = (Functor.LaxMonoidal.μ Z.toFunctor circle circle ≫ Z.map (Hom.mk W)).hom := by
  rw [Hom.mk_eq_mk h.equiv_pants]
  rfl

/-- The unit is the image of the class of any standard disc, whichever one is picked. -/
theorem circleUnit_eq_of_isStandardDisc {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W ι) :
    circleUnit Z = (Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map (Hom.mk W)).hom := by
  rw [Hom.mk_eq_mk h.equiv_disc]
  rfl

/-- The coproduct is the image of the class of any bordism whose reverse is a standard pair of
pants, so it does not depend on the pair of pants that is reversed. -/
theorem circleComul_eq_of_isStandardPants_reverse {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) {W : BordismB circle (circle.sum circle)}
    {ι : W.carrier → ℂ} (h : IsStandardPants W.reverse ι) :
    circleComul Z =
      (Z.map (Hom.mk W) ≫ Functor.OplaxMonoidal.δ Z.toFunctor circle circle).hom := by
  have e : W.Equiv copants :=
    reverse_equiv_reverse_iff.1 ((reverse_reverse pants).symm ▸ h.equiv_pants)
  rw [Hom.mk_eq_mk e]
  rfl

/-- The counit is the image of the class of any bordism whose reverse is a standard disc, so it
does not depend on the disc that is reversed. -/
theorem circleCounit_eq_of_isStandardDisc_reverse {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) {W : BordismB circle (ClosedOrientedManifold.empty 1)}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W.reverse ι) :
    circleCounit Z = (Z.map (Hom.mk W) ≫ Functor.OplaxMonoidal.η Z.toFunctor).hom := by
  have e : W.Equiv cap :=
    reverse_equiv_reverse_iff.1 ((reverse_reverse disc).symm ▸ h.equiv_disc)
  rw [Hom.mk_eq_mk e]
  rfl

/-! ### The laws that hold in every theory -/

/-- In every two-dimensional theory the unit of the circle is a left unit of the product on the
circle: capping the first leg of the pair of pants by the disc gives the cylinder. -/
theorem circleMul_circleUnit_tmul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (r : k) (a : Z.obj circle) : circleMul Z (circleUnit Z r ⊗ₜ a) = r • a :=
  Z.toFunctor.inducedMul_inducedUnit_left_apply (Hom.mk pants) (Hom.mk disc)
    mk_disc_whiskerRight_comp_mk_pants r a

/-- In every two-dimensional theory the unit of the circle is a right unit of the product on
the circle: capping the second leg of the pair of pants by the disc gives the cylinder. -/
theorem circleMul_tmul_circleUnit {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a : Z.obj circle) (r : k) : circleMul Z (a ⊗ₜ circleUnit Z r) = r • a :=
  Z.toFunctor.inducedMul_inducedUnit_right_apply (Hom.mk pants) (Hom.mk disc)
    whiskerLeft_mk_disc_comp_mk_pants a r

/-- In every two-dimensional theory the product on the circle is commutative: exchanging the
two legs of the pair of pants changes nothing. -/
theorem circleMul_comm {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a b : Z.obj circle) : circleMul Z (a ⊗ₜ b) = circleMul Z (b ⊗ₜ a) :=
  Z.toFunctor.inducedMul_comm_apply (Hom.mk pants) braiding_hom_comp_mk_pants a b

/-- In every two-dimensional theory the counit of the circle, applied to the first factor of the
coproduct of `a`, leaves `1 ⊗ a`: the left counit law. -/
theorem rTensor_circleCounit_comp_circleComul {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) :
    (circleCounit Z).rTensor (Z.obj circle) ∘ₗ circleComul Z =
      TensorProduct.mk k k (Z.obj circle) 1 :=
  Z.toFunctor.rTensor_inducedCounit_comp_inducedComul (Hom.mk copants) (Hom.mk cap)
    mk_copants_comp_mk_cap_whiskerRight

/-- In every two-dimensional theory the counit of the circle, applied to the second factor of
the coproduct of `a`, leaves `a ⊗ 1`: the right counit law. -/
theorem lTensor_circleCounit_comp_circleComul {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) :
    (circleCounit Z).lTensor (Z.obj circle) ∘ₗ circleComul Z =
      (TensorProduct.mk k (Z.obj circle) k).flip 1 :=
  Z.toFunctor.lTensor_inducedCounit_comp_inducedComul (Hom.mk copants) (Hom.mk cap)
    mk_copants_comp_whiskerLeft_mk_cap

/-- In every two-dimensional theory the coproduct on the circle is cocommutative: exchanging
the two legs of the reversed pair of pants changes nothing. -/
theorem comm_comp_circleComul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) :
    (TensorProduct.comm k (Z.obj circle) (Z.obj circle)).toLinearMap ∘ₗ circleComul Z =
      circleComul Z :=
  Z.toFunctor.inducedComul_comm (Hom.mk copants) mk_copants_comp_braiding_hom

/-- In every two-dimensional theory the product on the circle is associative: the two ways of
gluing two pairs of pants into a surface from three circles to one give the same class of
surfaces. -/
theorem circleMul_assoc {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a b c : Z.obj circle) :
    circleMul Z (circleMul Z (a ⊗ₜ b) ⊗ₜ c) = circleMul Z (a ⊗ₜ circleMul Z (b ⊗ₜ c)) :=
  Z.toFunctor.inducedMul_assoc_apply (Hom.mk pants) mk_pants_whiskerRight_comp_mk_pants a b c

/-- In every two-dimensional theory the coproduct on the circle is coassociative: the reverse
of the associativity of the pair of pants. -/
theorem circleComul_coassoc {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) :
    (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).toLinearMap ∘ₗ
        (circleComul Z).rTensor (Z.obj circle) ∘ₗ circleComul Z =
      (circleComul Z).lTensor (Z.obj circle) ∘ₗ circleComul Z :=
  Z.toFunctor.inducedComul_coassoc (Hom.mk copants)
    (Hom.reverse_comp_whiskerLeft_reverse mk_pants_whiskerRight_comp_mk_pants)

/-- In every two-dimensional theory the Frobenius law holds on the circle: the coproduct of a
product `a b` is the coproduct of `b` multiplied by `a` in its first factor,
`Δ (a b) = (μ ⊗ id) (a ⊗ Δ b)`.  A pair of pants followed by a reversed pair of pants is the
same surface as a reversed pair of pants on the second circle followed by a pair of pants on
the first two. -/
theorem circleComul_circleMul_tmul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a b : Z.obj circle) :
    circleComul Z (circleMul Z (a ⊗ₜ b)) =
      (circleMul Z).rTensor (Z.obj circle)
        ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm
          (a ⊗ₜ circleComul Z b)) :=
  LinearMap.congr_fun (Z.toFunctor.inducedComul_comp_inducedMul_eq_rTensor (Hom.mk pants)
    (Hom.mk copants) mk_pants_comp_mk_copants) (a ⊗ₜ b)

/-- In every two-dimensional theory the second Frobenius law holds on the circle: the coproduct
of a product `a b` is the coproduct of `a` multiplied by `b` in its second factor,
`Δ (a b) = (id ⊗ μ) (Δ a ⊗ b)`. -/
theorem circleComul_circleMul_tmul' {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a b : Z.obj circle) :
    circleComul Z (circleMul Z (a ⊗ₜ b)) =
      (circleMul Z).lTensor (Z.obj circle)
        ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle))
          (circleComul Z a ⊗ₜ b)) :=
  LinearMap.congr_fun (Z.toFunctor.inducedComul_comp_inducedMul_eq_lTensor (Hom.mk pants)
    (Hom.mk copants) (Hom.comp_reverse_eq_of_comp_reverse_eq mk_pants_comp_mk_copants)) (a ⊗ₜ b)

/-- In every two-dimensional theory gluing a handle onto the cylinder multiplies by the handle
element `α = μ (Δ (η 1))`, the image of the torus with one outgoing circle: `μ (Δ a) = a α` for
every `a`, by the Frobenius law, the unit law and associativity. -/
theorem circleMul_circleComul {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))
    (a : Z.obj circle) :
    circleMul Z (circleComul Z a) =
      circleMul Z (a ⊗ₜ circleMul Z (circleComul Z (circleUnit Z 1))) := by
  have h1 : circleComul Z a = (circleMul Z).rTensor (Z.obj circle)
      ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm
        (a ⊗ₜ circleComul Z (circleUnit Z 1))) := by
    rw [← circleComul_circleMul_tmul, circleMul_tmul_circleUnit, one_smul]
  have h2 : ∀ x : Z.obj circle ⊗[k] Z.obj circle,
      circleMul Z ((circleMul Z).rTensor (Z.obj circle)
        ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm (a ⊗ₜ x))) =
      circleMul Z (a ⊗ₜ circleMul Z x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, circleMul_assoc]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy, map_add,
        TensorProduct.tmul_add, map_add]
  rw [h1, h2]

/-- In every two-dimensional theory the coproduct of the unit, `c = Δ (η 1)`, is a copairing for
the pairing `(a, b) ↦ ε (a b)` on the circle: `(ε μ ⊗ id) (a ⊗ c) = 1 ⊗ a` for every `a`, by the
Frobenius law, the unit law and the counit law. -/
theorem circleCounit_circleMul_rTensor_tmul_circleComul_circleUnit {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) (a : Z.obj circle) :
    (circleCounit Z ∘ₗ circleMul Z).rTensor (Z.obj circle)
        ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm
          (a ⊗ₜ circleComul Z (circleUnit Z 1))) = (1 : k) ⊗ₜ[k] a := by
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, ← circleComul_circleMul_tmul,
    circleMul_tmul_circleUnit, one_smul]
  exact LinearMap.congr_fun (rTensor_circleCounit_comp_circleComul Z) a

/-- In every two-dimensional theory the coproduct of the unit is a copairing for the pairing
`(a, b) ↦ ε (a b)` on the circle, on the other side as well: `(id ⊗ ε μ) (c ⊗ a) = a ⊗ 1` for
every `a`. -/
theorem circleCounit_circleMul_lTensor_circleComul_circleUnit_tmul {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) (a : Z.obj circle) :
    (circleCounit Z ∘ₗ circleMul Z).lTensor (Z.obj circle)
        (TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)
          (circleComul Z (circleUnit Z 1) ⊗ₜ a)) = a ⊗ₜ[k] (1 : k) := by
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← circleComul_circleMul_tmul',
    circleMul_circleUnit_tmul, one_smul]
  exact LinearMap.congr_fun (lTensor_circleCounit_comp_circleComul Z) a

/-- In every two-dimensional theory the pairing `(a, b) ↦ ε (a b)` on the circle is
non-degenerate: an element `a` with `ε (a b) = 0` for every `b` is zero.  Indeed `a` is
recovered from the functional `b ↦ ε (a b)` and the coproduct of the unit,
`a = (ε μ ⊗ id) (a ⊗ Δ (η 1))`. -/
theorem eq_zero_of_circleCounit_circleMul_eq_zero {k : Type u} [CommRing k]
    (Z : TQFT 1 (ModuleCat.{u} k)) (a : Z.obj circle)
    (h : ∀ b : Z.obj circle, circleCounit Z (circleMul Z (a ⊗ₜ b)) = 0) : a = 0 := by
  have h1 : ∀ x : Z.obj circle ⊗[k] Z.obj circle,
      (circleCounit Z ∘ₗ circleMul Z).rTensor (Z.obj circle)
        ((TensorProduct.assoc k (Z.obj circle) (Z.obj circle) (Z.obj circle)).symm
          (a ⊗ₜ x)) = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply, h b,
        TensorProduct.zero_tmul]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, add_zero]
  have h2 := congrArg (TensorProduct.lid k (Z.obj circle))
    (circleCounit_circleMul_rTensor_tmul_circleComul_circleUnit Z a)
  rw [h1, map_zero, TensorProduct.lid_tmul, one_smul] at h2
  exact h2.symm

/-! ### The colouring theory -/

/-- Every colouring of the circle is constant, and the constant colourings of distinct colours
are distinct: the colourings of the circle are the colours. -/
theorem bijective_const_circle (κ : Type) :
    Function.Bijective fun a : κ => LocallyConstant.const circle.carrier a :=
  have _ := connectedSpace_circle
  ⟨const_injective circle, fun ψ => ⟨ψ (Classical.arbitrary circle.carrier), (ψ.eq_const _).symm⟩⟩

/-- In the colouring theory the product on the circle multiplies the values of two functions
at every colouring of the circle. -/
theorem circleMul_colouringTQFT_apply (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (f g : LocallyConstant circle.carrier κ → k) (ψ : LocallyConstant circle.carrier κ) :
    circleMul (colouringTQFT k κ 1) (f ⊗ₜ g) ψ = f ψ * g ψ := by
  have _ := connectedSpace_circle
  have _ := connectedSpace_pants
  change colourMap k κ pants (tensorMap k κ circle circle (f ⊗ₜ g)) ψ = f ψ * g ψ
  obtain ⟨a, rfl⟩ := (bijective_const_circle κ).2 ψ
  rw [colourMap_apply_const]
  rfl

/-- In the colouring theory the unit of the circle sends a scalar `r` to the constant function
with value `r` on the colourings of the circle. -/
theorem circleUnit_colouringTQFT_apply (k : Type u) [CommRing k] (κ : Type) [Finite κ] (r : k)
    (ψ : LocallyConstant circle.carrier κ) :
    circleUnit (colouringTQFT k κ 1) r ψ = r := by
  have _ := connectedSpace_circle
  have _ := connectedSpace_disc
  change colourMap k κ disc (unitMap k κ 1 r) ψ = r
  obtain ⟨a, rfl⟩ := (bijective_const_circle κ).2 ψ
  rw [colourMap_apply_const]
  rfl

/-- In the colouring theory the counit of the circle sends a function to the sum of its values
at the constant colourings of the circle. -/
theorem circleCounit_colouringTQFT_apply (k : Type u) [CommRing k] (κ : Type) [Fintype κ]
    (f : LocallyConstant circle.carrier κ → k) :
    circleCounit (colouringTQFT k κ 1) f =
      ∑ a : κ, f (LocallyConstant.const circle.carrier a) := by
  obtain ⟨c₀, hc₀⟩ := exists_forall_eq_empty 1 κ
  have _ := connectedSpace_cap
  have h1 : unitMap k κ 1 (circleCounit (colouringTQFT k κ 1) f) = colourMap k κ cap f := by
    unfold circleCounit
    rw [η_colouringTQFT]
    exact congrArg (fun φ => φ.hom (colourMap k κ cap f)) (εIso k κ 1).inv_hom_id
  have h : circleCounit (colouringTQFT k κ 1) f = colourMap k κ cap f c₀ := by
    rw [← h1]
    rfl
  rw [h, colourMap_apply_of_isEmpty]

/-- In the colouring theory the coproduct of the circle sends the indicator function of a
colouring of the circle to its tensor square. -/
theorem circleComul_colouringTQFT_single (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    [DecidableEq (LocallyConstant circle.carrier κ)] (a : κ) :
    circleComul (colouringTQFT k κ 1)
        (Pi.single (LocallyConstant.const circle.carrier a) (1 : k)) =
      (Pi.single (LocallyConstant.const circle.carrier a) (1 : k) :
          LocallyConstant circle.carrier κ → k) ⊗ₜ[k]
        (Pi.single (LocallyConstant.const circle.carrier a) (1 : k) :
          LocallyConstant circle.carrier κ → k) := by
  let _ : DecidableEq (LocallyConstant (circle.sum circle).carrier κ) := Classical.decEq _
  have _ := connectedSpace_circle
  have _ := connectedSpace_copants
  set e : LocallyConstant circle.carrier κ → k :=
    Pi.single (LocallyConstant.const circle.carrier a) (1 : k) with he
  have h1 : tensorMap k κ circle circle (circleComul (colouringTQFT k κ 1) e) =
      colourMap k κ copants e := by
    unfold circleComul
    rw [δ_colouringTQFT]
    exact congrArg (fun φ => φ.hom (colourMap k κ copants e)) (μIso k κ circle circle).inv_hom_id
  refine (tensorMap_bijective (k := k) (κ := κ) (M := circle) (M' := circle)).1 ?_
  rw [h1, he, tensorMap_single, sumEquiv_symm_const, colourMap_single_const]

/-- In the colouring theory the product on the circle is the pointwise product of the algebra
of functions on the colourings of the circle. -/
theorem circleMul_colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Finite κ] :
    circleMul (colouringTQFT k κ 1) = LinearMap.mul' k (LocallyConstant circle.carrier κ → k) :=
  TensorProduct.ext' fun f g => funext fun ψ => circleMul_colouringTQFT_apply k κ f g ψ

/-- In the colouring theory the unit of the circle is the unit of the algebra of functions on
the colourings of the circle. -/
theorem circleUnit_colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Finite κ] :
    circleUnit (colouringTQFT k κ 1) =
      Algebra.linearMap k (LocallyConstant circle.carrier κ → k) :=
  LinearMap.ext fun r => funext fun ψ => circleUnit_colouringTQFT_apply k κ r ψ

/-- In the colouring theory the product on the circle is associative. -/
theorem circleMul_colouringTQFT_assoc (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (a b c : LocallyConstant circle.carrier κ → k) :
    circleMul (colouringTQFT k κ 1) (circleMul (colouringTQFT k κ 1) (a ⊗ₜ b) ⊗ₜ c) =
      circleMul (colouringTQFT k κ 1) (a ⊗ₜ circleMul (colouringTQFT k κ 1) (b ⊗ₜ c)) := by
  funext ψ
  have h1 := circleMul_colouringTQFT_apply k κ (circleMul (colouringTQFT k κ 1) (a ⊗ₜ b)) c ψ
  have h2 := circleMul_colouringTQFT_apply k κ a b ψ
  have h3 := circleMul_colouringTQFT_apply k κ a (circleMul (colouringTQFT k κ 1) (b ⊗ₜ c)) ψ
  have h4 := circleMul_colouringTQFT_apply k κ b c ψ
  exact h1.trans ((congrArg (· * c ψ) h2).trans ((mul_assoc _ _ _).trans
    ((congrArg (a ψ * ·) h4.symm).trans h3.symm)))

/-- In the colouring theory the product on the circle is commutative. -/
theorem circleMul_colouringTQFT_comm (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (a b : LocallyConstant circle.carrier κ → k) :
    circleMul (colouringTQFT k κ 1) (a ⊗ₜ b) = circleMul (colouringTQFT k κ 1) (b ⊗ₜ a) := by
  funext ψ
  exact (circleMul_colouringTQFT_apply k κ a b ψ).trans
    ((mul_comm _ _).trans (circleMul_colouringTQFT_apply k κ b a ψ).symm)

/-- In the colouring theory the image of `1` under the unit of the circle is a unit of the
product on the circle. -/
theorem circleMul_circleUnit_colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Finite κ]
    (a : LocallyConstant circle.carrier κ → k) :
    circleMul (colouringTQFT k κ 1) (circleUnit (colouringTQFT k κ 1) 1 ⊗ₜ a) = a := by
  funext ψ
  have h1 := circleMul_colouringTQFT_apply k κ (circleUnit (colouringTQFT k κ 1) 1) a ψ
  have h2 := circleUnit_colouringTQFT_apply k κ 1 ψ
  exact h1.trans ((congrArg (· * a ψ) h2).trans (one_mul _))

/-- In the colouring theory the counit of the circle takes the image of `1` under the unit to
the number of colours: the value of the theory on the sphere. -/
theorem circleCounit_circleUnit_colouringTQFT (k : Type u) [CommRing k] (κ : Type) [Fintype κ] :
    circleCounit (colouringTQFT k κ 1) (circleUnit (colouringTQFT k κ 1) 1) =
      (Fintype.card κ : k) := by
  refine (circleCounit_colouringTQFT_apply k κ (circleUnit (colouringTQFT k κ 1) 1)).trans ?_
  simp [circleUnit_colouringTQFT_apply]

/-- In the colouring theory the product of the coproduct of the indicator function of a
colouring of the circle is that function. -/
theorem circleMul_circleComul_colouringTQFT_single (k : Type u) [CommRing k] (κ : Type)
    [Finite κ] [DecidableEq (LocallyConstant circle.carrier κ)] (a : κ) :
    circleMul (colouringTQFT k κ 1) (circleComul (colouringTQFT k κ 1)
        (Pi.single (LocallyConstant.const circle.carrier a) (1 : k))) =
      Pi.single (LocallyConstant.const circle.carrier a) (1 : k) := by
  refine (congrArg (circleMul (colouringTQFT k κ 1))
    (circleComul_colouringTQFT_single k κ a)).trans ?_
  funext ψ
  refine (circleMul_colouringTQFT_apply k κ _ _ ψ).trans ?_
  by_cases h : ψ = LocallyConstant.const circle.carrier a
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

/-! ### The state sum theory of a commutative Frobenius algebra -/

section StateSum

variable (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
  [Coalgebra k A] [FrobeniusAlgebra k A]

/-- In the state sum theory of a commutative Frobenius algebra `A`, whose value on the circle is
identified with `A`, the product on the circle is the product of `A`. -/
theorem circleMul_stateSumTQFT (x y : (stateSumTQFT G k A).obj circle) :
    stateSumCircleEquiv k A (circleMul (stateSumTQFT G k A) (x ⊗ₜ y)) =
      stateSumCircleEquiv k A x * stateSumCircleEquiv k A y :=
  LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_pants G k A) (x ⊗ₜ y)

/-- In the state sum theory of a commutative Frobenius algebra `A` the unit on the circle is the
unit of `A`. -/
theorem circleUnit_stateSumTQFT (r : k) :
    stateSumCircleEquiv k A (circleUnit (stateSumTQFT G k A) r) = algebraMap k A r :=
  LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_disc G k A) r

/-- In the state sum theory of a commutative Frobenius algebra `A` the coproduct on the circle
is the coproduct of `A`. -/
theorem circleComul_stateSumTQFT (x : (stateSumTQFT G k A).obj circle) :
    TensorProduct.map (stateSumCircleEquiv k A).toLinearMap (stateSumCircleEquiv k A).toLinearMap
        (circleComul (stateSumTQFT G k A) x) =
      Coalgebra.comul (stateSumCircleEquiv k A x) := by
  unfold circleComul
  rw [δ_stateSumTQFT]
  exact (LinearMap.congr_fun (comul_comp_stateSumCircleEquiv G k A) x).symm

/-- In the state sum theory of a commutative Frobenius algebra `A` the counit on the circle is
the counit of `A`. -/
theorem circleCounit_stateSumTQFT (x : (stateSumTQFT G k A).obj circle) :
    circleCounit (stateSumTQFT G k A) x = Coalgebra.counit (stateSumCircleEquiv k A x) := by
  unfold circleCounit
  rw [η_stateSumTQFT]
  exact (LinearMap.congr_fun (counit_comp_stateSumCircleEquiv G k A) x).symm

/-- In the state sum theory of a commutative Frobenius algebra `A` the product of the coproduct
on the circle, the image of the surface of genus one between two circles, is the product of the
coproduct of `A`. -/
theorem circleMul_circleComul_stateSumTQFT (x : (stateSumTQFT G k A).obj circle) :
    stateSumCircleEquiv k A
        (circleMul (stateSumTQFT G k A) (circleComul (stateSumTQFT G k A) x)) =
      LinearMap.mul' k A (Coalgebra.comul (stateSumCircleEquiv k A x)) :=
  (LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_pants G k A)
    (circleComul (stateSumTQFT G k A) x)).trans
    (congrArg (LinearMap.mul' k A) (circleComul_stateSumTQFT G k A x))

/-- In the state sum theory of a commutative Frobenius algebra `A`, gluing `g` handles onto the
cylinder multiplies by the `g`-th power of the handle element `μ (Δ 1)` of `A`. -/
theorem iterate_circleMul_circleComul_stateSumTQFT (g : ℕ)
    (x : (stateSumTQFT G k A).obj circle) :
    stateSumCircleEquiv k A
        ((circleMul (stateSumTQFT G k A) ∘ₗ circleComul (stateSumTQFT G k A))^[g] x) =
      stateSumCircleEquiv k A x * LinearMap.mul' k A (Coalgebra.comul (1 : A)) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Function.iterate_succ_apply', LinearMap.comp_apply, circleMul_circleComul_stateSumTQFT,
      FrobeniusAlgebra.mul'_comul_eq_mul_left, ih, pow_succ, mul_assoc]

/-- In the state sum theory of a commutative Frobenius algebra `A` the closed surface of genus
`g`, a disc followed by `g` handles and a reversed disc, has the value `ε (α ^ g)`, where
`α = μ (Δ 1)` is the handle element of `A`. -/
theorem circleCounit_iterate_circleUnit_stateSumTQFT (g : ℕ) :
    circleCounit (stateSumTQFT G k A)
        ((circleMul (stateSumTQFT G k A) ∘ₗ circleComul (stateSumTQFT G k A))^[g]
          (circleUnit (stateSumTQFT G k A) 1)) =
      Coalgebra.counit (LinearMap.mul' k A (Coalgebra.comul (1 : A)) ^ g) := by
  rw [circleCounit_stateSumTQFT, iterate_circleMul_circleComul_stateSumTQFT,
    circleUnit_stateSumTQFT, map_one, one_mul]

end StateSum

/-- Over every commutative ring `k` there is a two-dimensional theory whose value on the circle
is the algebra `k[X]/(X²)` of dual numbers, with `X` written `ε`: the product and the unit on
the circle are those of the dual numbers, the counit reads off the coefficient of `X`, so it is
`0` at `1` and `1` at `X`, the coproduct sends `1` to `1 ⊗ X + X ⊗ 1` and `X` to `X ⊗ X`, and
the product of the coproduct of `1` is `2 X`. -/
theorem exists_tqft_dualNumber (k : Type u) [CommRing k] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] DualNumber k),
      (∀ x y, φ (circleMul Z (x ⊗ₜ y)) = φ x * φ y) ∧ φ (circleUnit Z 1) = 1 ∧
      (∀ x, circleCounit Z x = (φ x).snd) ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap (circleComul Z (φ.symm 1)) =
        (1 : DualNumber k) ⊗ₜ[k] DualNumber.eps + DualNumber.eps ⊗ₜ[k] 1 ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap (circleComul Z (φ.symm DualNumber.eps)) =
        (DualNumber.eps : DualNumber k) ⊗ₜ[k] DualNumber.eps ∧
      φ (circleMul Z (circleComul Z (φ.symm 1))) = 2 • (DualNumber.eps : DualNumber k) := by
  let _ := Frobenius.dualNumberCoalgebra k
  have : FrobeniusAlgebra k (DualNumber k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (DualNumber k) 1
  have h2 := circleComul_stateSumTQFT genusData k (DualNumber k)
    ((stateSumCircleEquiv k (DualNumber k)).symm 1)
  have h3 := circleComul_stateSumTQFT genusData k (DualNumber k)
    ((stateSumCircleEquiv k (DualNumber k)).symm DualNumber.eps)
  have h4 := circleMul_circleComul_stateSumTQFT genusData k (DualNumber k)
    ((stateSumCircleEquiv k (DualNumber k)).symm 1)
  have c1 : Coalgebra.comul (1 : DualNumber k) =
      (1 : DualNumber k) ⊗ₜ[k] DualNumber.eps + DualNumber.eps ⊗ₜ[k] 1 := by
    refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]
  have c2 : Coalgebra.comul (DualNumber.eps : DualNumber k) =
      (DualNumber.eps : DualNumber k) ⊗ₜ[k] DualNumber.eps := by
    refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    simp [Fin.sum_univ_two, Frobenius.dualNumberLeft, Frobenius.dualNumberRight]
  rw [LinearEquiv.apply_symm_apply, c1] at h2
  rw [LinearEquiv.apply_symm_apply, c2] at h3
  rw [LinearEquiv.apply_symm_apply, Frobenius.mul'_comul_one_dualNumber] at h4
  exact ⟨stateSumTQFT genusData k (DualNumber k), stateSumCircleEquiv k (DualNumber k),
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _),
    fun x => circleCounit_stateSumTQFT genusData k _ x, h2, h3, h4⟩

/-- Over every commutative ring `k`, in a two-dimensional theory whose value on the circle is
the algebra of dual numbers with the counit that reads off the coefficient of `X`, the closed
surfaces have the values `0` for the sphere, `2` for the torus and `0` for every genus `g ≥ 2`:
the surface of genus `g` is a disc followed by `g` handles and a reversed disc. -/
theorem exists_tqft_dualNumber_closedSurface (k : Type u) [CommRing k] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] DualNumber k),
      (∀ x y, φ (circleMul Z (x ⊗ₜ y)) = φ x * φ y) ∧ φ (circleUnit Z 1) = 1 ∧
      (∀ x, circleCounit Z x = (φ x).snd) ∧ circleCounit Z (circleUnit Z 1) = 0 ∧
      circleCounit Z (circleMul Z (circleComul Z (circleUnit Z 1))) = 2 ∧
      ∀ g : ℕ, 2 ≤ g →
        circleCounit Z ((circleMul Z ∘ₗ circleComul Z)^[g] (circleUnit Z 1)) = 0 := by
  let _ := Frobenius.dualNumberCoalgebra k
  have : FrobeniusAlgebra k (DualNumber k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (DualNumber k) 1
  have hg := circleCounit_iterate_circleUnit_stateSumTQFT genusData k (DualNumber k)
  simp only [Frobenius.mul'_comul_one_dualNumber] at hg
  have hsq : (2 • (DualNumber.eps : DualNumber k)) ^ 2 = 0 := by
    rw [smul_pow, sq (DualNumber.eps : DualNumber k), DualNumber.eps_mul_eps, smul_zero]
  refine ⟨stateSumTQFT genusData k (DualNumber k), stateSumCircleEquiv k (DualNumber k),
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _),
    fun x => circleCounit_stateSumTQFT genusData k _ x, ?_, ?_, fun g hg2 => ?_⟩
  · refine (hg 0).trans ?_
    rw [pow_zero]
    exact (TrivSqZeroExt.snd_one : (1 : DualNumber k).snd = 0)
  · refine (hg 1).trans ?_
    rw [pow_one]
    change (2 • (DualNumber.eps : DualNumber k)).snd = 2
    rw [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  · refine (hg g).trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hg2
    rw [pow_add, hsq, zero_mul, map_zero]

/-- Over every commutative ring `k`, for every family `θ` of units indexed by a finite set `ι`,
there is a two-dimensional theory whose value on the circle is the algebra `ι → k` of functions
on `ι`, a product of copies of `k` with the indicator functions `e i` as idempotents (so a
semisimple algebra when `k` is a field): the product and the unit on the circle are the
pointwise ones, the counit is the weighted sum `a ↦ ∑ i, θ i * a i`, so it is `θ i` at `e i`,
the coproduct sends `e i` to `θ i⁻¹ • (e i ⊗ e i)`, and the product of the coproduct of `1` is
the function `i ↦ θ i⁻¹`. -/
theorem exists_tqft_weighted (k : Type u) [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (θ : ι → kˣ) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] (ι → k)),
      (∀ x y, φ (circleMul Z (x ⊗ₜ y)) = φ x * φ y) ∧ φ (circleUnit Z 1) = 1 ∧
      (∀ x, circleCounit Z x = ∑ i, (θ i : k) * φ x i) ∧
      (∀ i, circleCounit Z (φ.symm (Pi.single i 1)) = θ i) ∧
      (∀ i, TensorProduct.map φ.toLinearMap φ.toLinearMap
          (circleComul Z (φ.symm (Pi.single i 1))) =
        (↑(θ i)⁻¹ : k) • ((Pi.single i 1 : ι → k) ⊗ₜ[k] (Pi.single i 1 : ι → k))) ∧
      φ (circleMul Z (circleComul Z (φ.symm 1))) = fun i => (↑(θ i)⁻¹ : k) := by
  let _ := Frobenius.weightedCoalgebra k θ
  have : FrobeniusAlgebra k (ι → k) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (ι → k) 1
  have h2 := fun i : ι => circleComul_stateSumTQFT genusData k (ι → k)
    ((stateSumCircleEquiv k (ι → k)).symm (Pi.single i 1))
  have h4 := circleMul_circleComul_stateSumTQFT genusData k (ι → k)
    ((stateSumCircleEquiv k (ι → k)).symm 1)
  have h5 : ∀ x, circleCounit (stateSumTQFT genusData k (ι → k)) x =
      ∑ i, (θ i : k) * stateSumCircleEquiv k (ι → k) x i := fun x =>
    (circleCounit_stateSumTQFT genusData k _ x).trans (Frobenius.weightedForm_apply k θ _)
  rw [LinearEquiv.apply_symm_apply, Frobenius.mul'_comul_one_weighted] at h4
  refine ⟨stateSumTQFT genusData k (ι → k), stateSumCircleEquiv k (ι → k),
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _), h5, fun i => ?_, fun i => ?_, h4⟩
  · have h := circleCounit_stateSumTQFT genusData k (ι → k)
      ((stateSumCircleEquiv k (ι → k)).symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply] at h
    refine h.trans ((Frobenius.weightedForm_apply k θ _).trans ?_)
    simp [Pi.single_apply]
  · have h := h2 i
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.trans (Frobenius.weightedCoalgebra_comul_single k θ i)

/-- Over every commutative ring `k` and for every finite commutative group `G` there is a
two-dimensional theory whose value on the circle is the group algebra `k[G]`, the functions on
`G` under convolution: the product on the circle is that of `k[G]`, the unit is the basis
element of the identity of `G` (the delta function at the identity), the counit reads off the
coefficient of the identity, so that the pairing `ε (g h)` of two group elements is `1` if
`g = h⁻¹` and `0` otherwise, and the coproduct sends a group element `g` to
`∑ h, g h ⊗ h⁻¹`. -/
theorem exists_tqft_groupAlgebra (k : Type u) [CommRing k] (G : Type u) [CommGroup G]
    [Fintype G] [DecidableEq G] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] MonoidAlgebra k G),
      (∀ x y, φ (circleMul Z (x ⊗ₜ y)) = φ x * φ y) ∧
      φ (circleUnit Z 1) = MonoidAlgebra.single 1 1 ∧
      (∀ x, circleCounit Z x = (φ x).coeff 1) ∧
      (∀ g h : G, circleCounit Z (circleMul Z (φ.symm (MonoidAlgebra.single g 1) ⊗ₜ
        φ.symm (MonoidAlgebra.single h 1))) = if g = h⁻¹ then 1 else 0) ∧
      ∀ g : G, TensorProduct.map φ.toLinearMap φ.toLinearMap
          (circleComul Z (φ.symm (MonoidAlgebra.single g 1))) =
        ∑ h : G, MonoidAlgebra.single (g * h) (1 : k) ⊗ₜ[k] MonoidAlgebra.single h⁻¹ (1 : k) := by
  let _ := Frobenius.groupCoalgebra k G
  have : FrobeniusAlgebra k (MonoidAlgebra k G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (MonoidAlgebra k G) 1
  have h2 := fun g h : G => circleMul_stateSumTQFT genusData k (MonoidAlgebra k G)
    ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm (MonoidAlgebra.single g 1))
    ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm (MonoidAlgebra.single h 1))
  have h3 := fun g : G => circleComul_stateSumTQFT genusData k (MonoidAlgebra k G)
    ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm (MonoidAlgebra.single g 1))
  have c : ∀ g : G, Coalgebra.comul (MonoidAlgebra.single g (1 : k)) =
      ∑ h : G, MonoidAlgebra.single (g * h) (1 : k) ⊗ₜ[k] MonoidAlgebra.single h⁻¹ (1 : k) := by
    intro g
    refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    simp [MonoidAlgebra.single_mul_single]
  simp only [LinearEquiv.apply_symm_apply, MonoidAlgebra.single_mul_single, mul_one] at h2
  simp only [LinearEquiv.apply_symm_apply, c] at h3
  refine ⟨stateSumTQFT genusData k (MonoidAlgebra k G), stateSumCircleEquiv k (MonoidAlgebra k G),
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _),
    fun x => circleCounit_stateSumTQFT genusData k _ x, fun g h => ?_, h3⟩
  refine ((circleCounit_stateSumTQFT genusData k _ _).trans
    (congrArg (Frobenius.groupForm k G) (h2 g h))).trans ?_
  change (MonoidAlgebra.single (g * h) (1 : k)).coeff 1 = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [mul_eq_one_iff_eq_inv]

/-- Over every commutative ring `k` and for every finite commutative group `G`, in a
two-dimensional theory whose value on the circle is the group algebra `k[G]` with the
coefficient of the identity as counit, the product of the coproduct of `1` is the order of `G`
times `1`, and the closed surface of genus `g`, a disc followed by `g` handles and a reversed
disc, has the value `|G| ^ g`. -/
theorem exists_tqft_groupAlgebra_closedSurface (k : Type u) [CommRing k] (G : Type u)
    [CommGroup G] [Fintype G] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] MonoidAlgebra k G),
      (∀ x y, φ (circleMul Z (x ⊗ₜ y)) = φ x * φ y) ∧
      φ (circleUnit Z 1) = MonoidAlgebra.single 1 1 ∧
      (∀ x, circleCounit Z x = (φ x).coeff 1) ∧
      φ (circleMul Z (circleComul Z (φ.symm 1))) = Fintype.card G • (1 : MonoidAlgebra k G) ∧
      ∀ g : ℕ, circleCounit Z ((circleMul Z ∘ₗ circleComul Z)^[g] (circleUnit Z 1)) =
        (Fintype.card G : k) ^ g := by
  let _ := Frobenius.groupCoalgebra k G
  have : FrobeniusAlgebra k (MonoidAlgebra k G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (MonoidAlgebra k G) 1
  have h4 := circleMul_circleComul_stateSumTQFT genusData k (MonoidAlgebra k G)
    ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm 1)
  rw [LinearEquiv.apply_symm_apply, Frobenius.mul'_comul_one_groupAlgebra] at h4
  have h5 := circleCounit_iterate_circleUnit_stateSumTQFT genusData k (MonoidAlgebra k G)
  simp only [Frobenius.mul'_comul_one_groupAlgebra] at h5
  refine ⟨stateSumTQFT genusData k (MonoidAlgebra k G), stateSumCircleEquiv k (MonoidAlgebra k G),
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _),
    fun x => circleCounit_stateSumTQFT genusData k _ x, h4, fun g => ?_⟩
  refine (h5 g).trans ?_
  change ((Fintype.card G • (1 : MonoidAlgebra k G)) ^ g).coeff 1 = _
  rw [smul_pow, one_pow]
  simp [MonoidAlgebra.one_def]

/-- Over every commutative ring `k` and for every finite commutative group `G` whose order is
invertible in `k` there is a two-dimensional theory whose value on the circle is the group
algebra `k[G]`, the functions on `G` under convolution, with the trace weighted down by the
order of `G`: the product on the circle is that of `k[G]`, the unit is the delta function at
the identity, the counit is the coefficient of the identity divided by the order of `G`, so the
counit of the unit is `1 / |G|`, the coproduct sends a group element `g` to
`|G| • ∑ h, g h ⊗ h⁻¹`, and the product of the coproduct of `1` is `|G|² • 1`. -/
theorem exists_tqft_groupAlgebra_normalised (k : Type u) [CommRing k] (G : Type u) [CommGroup G]
    [Fintype G] [Invertible (Fintype.card G : k)] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] MonoidAlgebra k G),
      (∀ x y, φ (circleMul Z (x ⊗ₜ y)) = φ x * φ y) ∧
      φ (circleUnit Z 1) = MonoidAlgebra.single 1 1 ∧
      (∀ x, circleCounit Z x = ⅟(Fintype.card G : k) * (φ x).coeff 1) ∧
      circleCounit Z (circleUnit Z 1) = ⅟(Fintype.card G : k) ∧
      (∀ g : G, TensorProduct.map φ.toLinearMap φ.toLinearMap
          (circleComul Z (φ.symm (MonoidAlgebra.single g 1))) =
        (Fintype.card G : k) •
          ∑ h : G, MonoidAlgebra.single (g * h) (1 : k) ⊗ₜ[k] MonoidAlgebra.single h⁻¹ (1 : k)) ∧
      φ (circleMul Z (circleComul Z (φ.symm 1))) =
        ((Fintype.card G : k) * (Fintype.card G : k)) • (1 : MonoidAlgebra k G) := by
  let c : kˣ := (unitOfInvertible (Fintype.card G : k))⁻¹
  have hc : (c : k) = ⅟(Fintype.card G : k) := by simp [c]
  have hc' : ((c⁻¹ : kˣ) : k) = (Fintype.card G : k) := by simp [c]
  let _ := Frobenius.scaledGroupCoalgebra k G c
  have : FrobeniusAlgebra k (MonoidAlgebra k G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (MonoidAlgebra k G) 1
  have h3 := fun g : G => circleComul_stateSumTQFT genusData k (MonoidAlgebra k G)
    ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm (MonoidAlgebra.single g 1))
  have h4 := circleMul_circleComul_stateSumTQFT genusData k (MonoidAlgebra k G)
    ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm 1)
  have h5 : ∀ x, circleCounit (stateSumTQFT genusData k (MonoidAlgebra k G)) x =
      ⅟(Fintype.card G : k) * (stateSumCircleEquiv k (MonoidAlgebra k G) x).coeff 1 := fun x => by
    rw [circleCounit_stateSumTQFT genusData k _ x, ← hc]
    rfl
  have cm : ∀ g : G, Coalgebra.comul (MonoidAlgebra.single g (1 : k)) =
      (Fintype.card G : k) •
        ∑ h : G, MonoidAlgebra.single (g * h) (1 : k) ⊗ₜ[k] MonoidAlgebra.single h⁻¹ (1 : k) := by
    intro g
    refine (Frobenius.copairingComul_apply _ _ _ _).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MonoidAlgebra.single_mul_single, one_mul, hc', TensorProduct.smul_tmul',
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [LinearEquiv.apply_symm_apply, cm] at h3
  rw [LinearEquiv.apply_symm_apply, Frobenius.mul'_comul_one_scaledGroup, hc'] at h4
  refine ⟨stateSumTQFT genusData k (MonoidAlgebra k G), stateSumCircleEquiv k (MonoidAlgebra k G),
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _), h5, ?_, h3, h4⟩
  rw [h5, h1]
  simp

/-- Over every commutative ring `k` and for every finite commutative group `G` whose order is
invertible in `k`, in a two-dimensional theory whose value on the circle is the group algebra
`k[G]` with the coefficient of the identity divided by the order of `G` as counit: for every
character `χ` of `G` the element `e = |G|⁻¹ • ∑ g, χ g • g` is an idempotent whose counit is
`1 / |G|²`; and the unit followed by `n` times the coproduct and the product and then the
counit, the image of the closed surface of genus `n`, is `|G| ^ (2 n) / |G|`. -/
theorem exists_tqft_groupAlgebra_normalised_projector (k : Type u) [CommRing k] (G : Type u)
    [CommGroup G] [Fintype G] [Invertible (Fintype.card G : k)] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] MonoidAlgebra k G),
      (∀ x y, φ (circleMul Z (x ⊗ₜ y)) = φ x * φ y) ∧
      (∀ x, circleCounit Z x = ⅟(Fintype.card G : k) * (φ x).coeff 1) ∧
      (∀ χ : G →* kˣ,
        circleMul Z
            (φ.symm (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k)) ⊗ₜ
              φ.symm (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k))) =
          φ.symm (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k)) ∧
        circleCounit Z
            (φ.symm (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k))) =
          ⅟(Fintype.card G : k) * ⅟(Fintype.card G : k)) ∧
      ∀ n : ℕ, circleCounit Z ((circleMul Z ∘ₗ circleComul Z)^[n] (circleUnit Z 1)) =
        ⅟(Fintype.card G : k) * (Fintype.card G : k) ^ (2 * n) := by
  let c : kˣ := (unitOfInvertible (Fintype.card G : k))⁻¹
  have hc : (c : k) = ⅟(Fintype.card G : k) := by simp [c]
  have hc' : ((c⁻¹ : kˣ) : k) = (Fintype.card G : k) := by simp [c]
  let _ := Frobenius.scaledGroupCoalgebra k G c
  have : FrobeniusAlgebra k (MonoidAlgebra k G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h5 : ∀ x, circleCounit (stateSumTQFT genusData k (MonoidAlgebra k G)) x =
      ⅟(Fintype.card G : k) * (stateSumCircleEquiv k (MonoidAlgebra k G) x).coeff 1 := fun x => by
    rw [circleCounit_stateSumTQFT genusData k _ x, ← hc]
    rfl
  refine ⟨stateSumTQFT genusData k (MonoidAlgebra k G), stateSumCircleEquiv k (MonoidAlgebra k G),
    circleMul_stateSumTQFT genusData k _, h5, fun χ => ?_, fun n => ?_⟩
  · have he : (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k)) *
        (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k)) =
        ⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k) := by
      rw [smul_mul_smul_comm, Finset.sum_mul_sum]
      have key : ∀ a : G, ∑ b : G, MonoidAlgebra.single a (χ a : k) *
          MonoidAlgebra.single b (χ b : k) = ∑ m : G, MonoidAlgebra.single m (χ m : k) := by
        intro a
        conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft a)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MonoidAlgebra.single_mul_single, Equiv.coe_mulLeft, map_mul, Units.val_mul]
      rw [Finset.sum_congr rfl fun a _ => key a, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_assoc, invOf_mul_self, mul_one]
    have hcoeff : (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k)).coeff 1 =
        ⅟(Fintype.card G : k) := by
      classical simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    generalize (⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k)) = e
      at he hcoeff ⊢
    have hm := circleMul_stateSumTQFT genusData k (MonoidAlgebra k G)
      ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm e)
      ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm e)
    have hn := h5 ((stateSumCircleEquiv k (MonoidAlgebra k G)).symm e)
    rw [LinearEquiv.apply_symm_apply, he] at hm
    rw [LinearEquiv.apply_symm_apply, hcoeff] at hn
    exact ⟨(LinearEquiv.eq_symm_apply _).mpr hm, hn⟩
  · have h6 := circleCounit_iterate_circleUnit_stateSumTQFT genusData k (MonoidAlgebra k G) n
    rw [Frobenius.mul'_comul_one_scaledGroup, hc', smul_pow, one_pow, map_smul] at h6
    refine h6.trans ?_
    have h7 : (Coalgebra.counit (1 : MonoidAlgebra k G) : k) = ⅟(Fintype.card G : k) := by
      rw [← hc]
      change (c : k) * (1 : MonoidAlgebra k G).coeff 1 = (c : k)
      simp [MonoidAlgebra.one_def]
    rw [h7, smul_eq_mul, ← sq, ← pow_mul, mul_comm]

/-- Over every commutative ring `k` there is a two-dimensional theory whose value on the circle
is the truncated polynomial algebra `k[X]/(X³)`: the product and the unit on the circle are
those of the algebra, and the coproduct sends `1` to `-1 ⊗ X² - X ⊗ X - X² ⊗ 1`, `X` to
`-X ⊗ X² - X² ⊗ X` and `X²` to `-X² ⊗ X²`. -/
theorem exists_tqft_truncated (k : Type u) [CommRing k] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k))
      (φ : Z.obj circle ≃ₗ[k] AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))
      (x : AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)),
      x = AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial k) ∧
      (∀ a b, φ (circleMul Z (a ⊗ₜ b)) = φ a * φ b) ∧ φ (circleUnit Z 1) = 1 ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap (circleComul Z (φ.symm 1)) =
        -(1 ⊗ₜ[k] (x ^ 2)) - x ⊗ₜ[k] x - (x ^ 2) ⊗ₜ[k] 1 ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap (circleComul Z (φ.symm x)) =
        -(x ⊗ₜ[k] (x ^ 2)) - (x ^ 2) ⊗ₜ[k] x ∧
      TensorProduct.map φ.toLinearMap φ.toLinearMap (circleComul Z (φ.symm (x ^ 2))) =
        -((x ^ 2) ⊗ₜ[k] (x ^ 2)) := by
  let _ := Frobenius.truncatedCoalgebra k
  have : FrobeniusAlgebra k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) 1
  have hd := fun a : AdjoinRoot (Polynomial.X ^ 3 : Polynomial k) =>
    circleComul_stateSumTQFT genusData k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))
      ((stateSumCircleEquiv k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))).symm a)
  simp only [LinearEquiv.apply_symm_apply] at hd
  exact ⟨stateSumTQFT genusData k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)),
    stateSumCircleEquiv k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)), AdjoinRoot.root _, rfl,
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _),
    (hd 1).trans (Frobenius.truncatedCoalgebra_comul_one k),
    (hd _).trans (Frobenius.truncatedCoalgebra_comul_root k),
    (hd _).trans (Frobenius.truncatedCoalgebra_comul_root_sq k)⟩

/-- Over every commutative ring `k`, in a two-dimensional theory whose value on the circle is
the truncated polynomial algebra `k[X]/(X³)`: the counit is `0` at `1` and at `X` and `-1` at
`X²`, the product of the coproduct of `1` is `-3 X²`, and the closed surface of genus `g`, a
disc followed by `g` handles and a reversed disc, has the value `3` for the torus, `g = 1`, and
`0` for the sphere and for every genus `g ≥ 2`. -/
theorem exists_tqft_truncated_closedSurface (k : Type u) [CommRing k] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k))
      (φ : Z.obj circle ≃ₗ[k] AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))
      (x : AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)),
      x = AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial k) ∧
      (∀ a b, φ (circleMul Z (a ⊗ₜ b)) = φ a * φ b) ∧ φ (circleUnit Z 1) = 1 ∧
      circleCounit Z (φ.symm 1) = 0 ∧ circleCounit Z (φ.symm x) = 0 ∧
      circleCounit Z (φ.symm (x ^ 2)) = -1 ∧
      φ (circleMul Z (circleComul Z (φ.symm 1))) = -(3 • x ^ 2) ∧
      ∀ g : ℕ, circleCounit Z ((circleMul Z ∘ₗ circleComul Z)^[g] (circleUnit Z 1)) =
        if g = 1 then 3 else 0 := by
  let _ := Frobenius.truncatedCoalgebra k
  have : FrobeniusAlgebra k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := circleUnit_stateSumTQFT genusData k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) 1
  have hc := fun a : AdjoinRoot (Polynomial.X ^ 3 : Polynomial k) =>
    circleCounit_stateSumTQFT genusData k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))
      ((stateSumCircleEquiv k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))).symm a)
  have h4 := circleMul_circleComul_stateSumTQFT genusData k
    (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))
    ((stateSumCircleEquiv k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))).symm 1)
  have hg := circleCounit_iterate_circleUnit_stateSumTQFT genusData k
    (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k))
  simp only [LinearEquiv.apply_symm_apply] at hc
  rw [LinearEquiv.apply_symm_apply, Frobenius.mul'_comul_one_truncated] at h4
  simp only [Frobenius.mul'_comul_one_truncated] at hg
  have hsq : (-(3 • AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial k) ^ 2)) ^ 2 = 0 := by
    have h : AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial k) ^ 4 = 0 :=
      Frobenius.truncated_root_pow_eq_zero k (by norm_num)
    linear_combination (9 : AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)) * h
  refine ⟨stateSumTQFT genusData k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)),
    stateSumCircleEquiv k (AdjoinRoot (Polynomial.X ^ 3 : Polynomial k)), AdjoinRoot.root _, rfl,
    circleMul_stateSumTQFT genusData k _, h1.trans (map_one _),
    (hc 1).trans (Frobenius.truncatedForm_one k), (hc _).trans (Frobenius.truncatedForm_root k),
    (hc _).trans (Frobenius.truncatedForm_root_sq k), h4, fun g => (hg g).trans ?_⟩
  rcases g with _ | _ | m
  · rw [pow_zero]
    exact (Frobenius.truncatedForm_one k).trans (by simp)
  · rw [zero_add, pow_one, map_neg, map_nsmul]
    refine (congrArg (fun t : k => -(3 • t)) (Frobenius.truncatedForm_root_sq k)).trans ?_
    simp
  · rw [if_neg (show ¬m + 1 + 1 = 1 by omega), add_assoc, add_comm m, pow_add, hsq, zero_mul,
      map_zero]

/-- Over every commutative ring `k` and for every finite group `G`, commutative or not, whose
order is invertible in `k` there is a two-dimensional theory whose value on the circle is the
centre of the group algebra `k[G]`, the class functions on `G` under convolution: every element
of the value has coefficients constant on the conjugacy classes of `G` and every such element
of `k[G]` occurs, the product on the circle is that of `k[G]`, the unit is the delta function at
the identity, and the counit is the coefficient of the identity divided by the order of `G`, so
the counit of the unit is `1 / |G|`. -/
theorem exists_tqft_groupAlgebra_center (k : Type u) [CommRing k] (G : Type u) [Group G]
    [Fintype G] [Invertible (Fintype.card G : k)] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k))
      (φ : Z.obj circle ≃ₗ[k] Subalgebra.center k (MonoidAlgebra k G)),
      (∀ x (g h : G), (φ x : MonoidAlgebra k G).coeff (h * g * h⁻¹) =
        (φ x : MonoidAlgebra k G).coeff g) ∧
      (∀ a : MonoidAlgebra k G, (∀ g h : G, a.coeff (h * g * h⁻¹) = a.coeff g) →
        ∃ x, (φ x : MonoidAlgebra k G) = a) ∧
      (∀ x y, (φ (circleMul Z (x ⊗ₜ y)) : MonoidAlgebra k G) = φ x * φ y) ∧
      (φ (circleUnit Z 1) : MonoidAlgebra k G) = MonoidAlgebra.single 1 1 ∧
      (∀ x, circleCounit Z x = ⅟(Fintype.card G : k) * (φ x : MonoidAlgebra k G).coeff 1) ∧
      circleCounit Z (circleUnit Z 1) = ⅟(Fintype.card G : k) := by
  let c : kˣ := (unitOfInvertible (Fintype.card G : k))⁻¹
  have hc : (c : k) = ⅟(Fintype.card G : k) := by simp [c]
  let _ := Frobenius.centerCoalgebra k G c
  have : FrobeniusAlgebra k (Subalgebra.center k (MonoidAlgebra k G)) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := (circleUnit_stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))
    1).trans (map_one _)
  have h2 := circleMul_stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))
  have h5 : ∀ x, circleCounit (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)))
      x = ⅟(Fintype.card G : k) *
        (stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G)) x :
          MonoidAlgebra k G).coeff 1 := fun x => by
    rw [circleCounit_stateSumTQFT genusData k _ x, ← hc]
    rfl
  refine ⟨stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)),
    stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G)),
    fun x => (Frobenius.mem_center_groupAlgebra_iff k G).mp
      (stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G)) x).2,
    fun a ha => ⟨(stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G))).symm
      ⟨a, (Frobenius.mem_center_groupAlgebra_iff k G).mpr ha⟩, ?_⟩,
    fun x y => congrArg Subtype.val (h2 x y), ?_, h5, ?_⟩
  · exact congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _)
  · exact (congrArg Subtype.val h1).trans MonoidAlgebra.one_def
  · have h7 := h5
      (circleUnit (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))) 1)
    rw [h1] at h7
    refine h7.trans ?_
    simp [MonoidAlgebra.one_def]

/-- Over every commutative ring `k` and for every finite group `G`, commutative or not, whose
order is invertible in `k`, in a two-dimensional theory whose value on the circle is the centre
of the group algebra `k[G]` with the coefficient of the identity divided by the order of `G` as
counit: the counit of the product of the coproduct of the unit, the image of the closed surface
of genus one, is the number of conjugacy classes of `G`, and for every character `χ` of `G` the
element `|G|⁻¹ • ∑ g, χ g • g` is an idempotent whose counit is `1 / |G|²`. -/
theorem exists_tqft_groupAlgebra_center_projector (k : Type u) [CommRing k] (G : Type u)
    [Group G] [Fintype G] [Invertible (Fintype.card G : k)] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k))
      (φ : Z.obj circle ≃ₗ[k] Subalgebra.center k (MonoidAlgebra k G)),
      (∀ x y, (φ (circleMul Z (x ⊗ₜ y)) : MonoidAlgebra k G) = φ x * φ y) ∧
      (∀ x, circleCounit Z x = ⅟(Fintype.card G : k) * (φ x : MonoidAlgebra k G).coeff 1) ∧
      circleCounit Z (circleMul Z (circleComul Z (circleUnit Z 1))) =
        (Nat.card (ConjClasses G) : k) ∧
      ∀ χ : G →* kˣ, ∃ e : Z.obj circle,
        (φ e : MonoidAlgebra k G) =
          ⅟(Fintype.card G : k) • ∑ g : G, MonoidAlgebra.single g (χ g : k) ∧
        circleMul Z (e ⊗ₜ e) = e ∧
        circleCounit Z e = ⅟(Fintype.card G : k) * ⅟(Fintype.card G : k) := by
  let c : kˣ := (unitOfInvertible (Fintype.card G : k))⁻¹
  have hc : (c : k) = ⅟(Fintype.card G : k) := by simp [c]
  let _ := Frobenius.centerCoalgebra k G c
  have : FrobeniusAlgebra k (Subalgebra.center k (MonoidAlgebra k G)) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h1 := (circleUnit_stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))
    1).trans (map_one _)
  have h2 := circleMul_stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))
  have h4 := circleMul_circleComul_stateSumTQFT genusData k
    (Subalgebra.center k (MonoidAlgebra k G))
    (circleUnit (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))) 1)
  have h5 : ∀ x, circleCounit (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)))
      x = ⅟(Fintype.card G : k) *
        (stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G)) x :
          MonoidAlgebra k G).coeff 1 := fun x => by
    rw [circleCounit_stateSumTQFT genusData k _ x, ← hc]
    rfl
  have h6 := circleCounit_stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))
    (circleMul (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)))
      (circleComul (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)))
        (circleUnit (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))) 1)))
  rw [h4, h1] at h6
  refine ⟨stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)),
    stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G)),
    fun x y => congrArg Subtype.val (h2 x y), h5,
    h6.trans (Frobenius.centerForm_mul'_comul_one k G c), fun χ => ?_⟩
  have h8 := h2
    ((stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G))).symm
      ⟨_, Frobenius.smul_sum_single_char_mem_center k G χ⟩)
    ((stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G))).symm
      ⟨_, Frobenius.smul_sum_single_char_mem_center k G χ⟩)
  have h9 := h5 ((stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G))).symm
    ⟨_, Frobenius.smul_sum_single_char_mem_center k G χ⟩)
  rw [LinearEquiv.apply_symm_apply] at h8 h9
  refine ⟨_, congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _),
    (LinearEquiv.eq_symm_apply _).mpr (h8.trans (Subtype.ext ?_)), h9.trans ?_⟩
  · exact Frobenius.smul_sum_single_char_mul_self k G χ
  · rw [Frobenius.coeff_smul_sum_single_char, map_one, Units.val_one, mul_one]

/-- Over every algebraically closed field `k` and for every finite group `G` whose order is
invertible in `k`, in a two-dimensional theory whose value on the circle is the centre of the
group algebra `k[G]`, the class functions on `G` under convolution, with the coefficient of the
identity divided by the order of `G` as counit: for every irreducible representation of `G` on
a finite-dimensional space `V`, with character `χ`, the class function `(dim V / |G|) χ` is an
idempotent whose counit is `(dim V)² / |G|²`. -/
theorem exists_tqft_groupAlgebra_center_character (k : Type u) [Field k] [IsAlgClosed k]
    (G : Type u) [Group G] [Fintype G] [Invertible (Fintype.card G : k)] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k))
      (φ : Z.obj circle ≃ₗ[k] Subalgebra.center k (MonoidAlgebra k G)),
      (∀ x y, (φ (circleMul Z (x ⊗ₜ y)) : MonoidAlgebra k G) = φ x * φ y) ∧
      (∀ x, circleCounit Z x = ⅟(Fintype.card G : k) * (φ x : MonoidAlgebra k G).coeff 1) ∧
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (ρ : Representation k G V) [ρ.IsIrreducible], ∃ e : Z.obj circle,
        (φ e : MonoidAlgebra k G) =
          (⅟(Fintype.card G : k) * (Module.finrank k V : k)) •
            ∑ g : G, MonoidAlgebra.single g (ρ.character g) ∧
        circleMul Z (e ⊗ₜ e) = e ∧
        circleCounit Z e = (⅟(Fintype.card G : k) * (Module.finrank k V : k)) ^ 2 := by
  let c : kˣ := (unitOfInvertible (Fintype.card G : k))⁻¹
  have hc : (c : k) = ⅟(Fintype.card G : k) := by simp [c]
  let _ := Frobenius.centerCoalgebra k G c
  have : FrobeniusAlgebra k (Subalgebra.center k (MonoidAlgebra k G)) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h2 := circleMul_stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G))
  have h5 : ∀ x, circleCounit (stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)))
      x = ⅟(Fintype.card G : k) *
        (stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G)) x :
          MonoidAlgebra k G).coeff 1 := fun x => by
    rw [circleCounit_stateSumTQFT genusData k _ x, ← hc]
    rfl
  refine ⟨stateSumTQFT genusData k (Subalgebra.center k (MonoidAlgebra k G)),
    stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G)),
    fun x y => congrArg Subtype.val (h2 x y), h5, fun V _ _ _ ρ _ => ?_⟩
  have hmem : (⅟(Fintype.card G : k) * (Module.finrank k V : k)) •
      ∑ g : G, MonoidAlgebra.single g (ρ.character g) ∈
        Subalgebra.center k (MonoidAlgebra k G) :=
    Subalgebra.smul_mem _ (Frobenius.sum_single_character_mem_center ρ) _
  have h8 := h2
    ((stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G))).symm ⟨_, hmem⟩)
    ((stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G))).symm ⟨_, hmem⟩)
  have h9 := h5 ((stateSumCircleEquiv k (Subalgebra.center k (MonoidAlgebra k G))).symm
    ⟨_, hmem⟩)
  rw [LinearEquiv.apply_symm_apply] at h8 h9
  refine ⟨_, congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _),
    (LinearEquiv.eq_symm_apply _).mpr (h8.trans (Subtype.ext ?_)), h9.trans ?_⟩
  · exact Frobenius.smul_sum_single_character_mul_self ρ
  · rw [Frobenius.coeff_one_smul_sum_single_character]
    ring

end BordismB.CircleAlgebraSanity
