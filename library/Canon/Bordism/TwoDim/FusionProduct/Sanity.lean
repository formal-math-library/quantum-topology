/-
Tests for the fusion product on the circle state space of a two-dimensional theory.
-/
import Canon.Bordism.TwoDim.FusionProduct
import Canon.Bordism.TwoDim.CircleAlgebra.Sanity
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.CircleLaws

/-!
# Tests for the fusion product

* The fusion product is the product `BordismB.TQFT.circleMul` that the theory induces on the
  circle, read as a bilinear map; it is the image of the pair of pants.
* It does not depend on the parametrisations of the three boundary circles of the pair of
  pants: reading the two incoming circles and the outgoing circle through any three
  orientation-preserving diffeomorphisms of the circle gives the same map.
* It is commutative and associative, the image of the disc is an identity element for it, and
  the pairing `(x, y) ↦ ε (x × y)` with the image `ε` of the reversed disc is non-degenerate.
* A morphism of theories preserves it.
* Examples: in gauge theory with a finite group `G` the circle space is the space of class
  functions on `G` and the fusion product is convolution; in the theory of the algebra of
  functions on a finite set the indicator functions are orthogonal idempotents; in the theory
  of the dual numbers `X × X = 0`.
* It is not the map of the surface of genus one with the same boundary, and not the map of the
  cylinder together with a reversed disc.
-/

namespace BordismB.FusionProductSanity

open scoped TensorProduct Manifold ContDiff

open CategoryTheory MonoidalCategory TQFT

universe u

section Laws

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The fusion product is the product that the theory induces on its value on the circle, read
as a bilinear map. -/
theorem fusionProduct_apply (x y : Z.obj circle) :
    Z.fusionProduct x y = Z.circleMul (x ⊗ₜ[k] y) :=
  rfl

/-- The fusion product of `x` and `y` is the image under the pair of pants of the element of
the value on two circles that corresponds to `x ⊗ y`. -/
theorem fusionProduct_eq_map_pants (x y : Z.obj circle) :
    Z.fusionProduct x y =
      (Z.map (Hom.mk pants)).hom ((Functor.LaxMonoidal.μ Z.toFunctor circle circle).hom
        (x ⊗ₜ[k] y)) :=
  rfl

/-- The class of the pair of pants does not depend on the parametrisations of its three
boundary circles: reading the two incoming circles through orientation-preserving
diffeomorphisms `d₁`, `d₂` of the circle and the outgoing circle through a third one `d₃` gives
the same morphism of the bordism category. -/
theorem mk_relabel_pants (d₁ d₂ d₃ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (h₁ : circle.orientation.Preserves circle.orientation d₁)
    (h₂ : circle.orientation.Preserves circle.orientation d₂)
    (h₃ : circle.orientation.Preserves circle.orientation d₃) :
    (Hom.mk ((pants.relabelIn (ClosedOrientedManifold.sumCongr d₁ d₂)
      (ClosedOrientedManifold.preserves_sumCongr h₁ h₂)).relabelOut d₃ h₃) :
        Hom (circle.sum circle) circle) = Hom.mk pants := by
  rw [← Hom.mk_comp_ofDiffeo, ← Hom.ofDiffeo_comp_mk, ← Hom.ofDiffeo_tensor_ofDiffeo d₁ h₁ d₂ h₂,
    Hom.ofDiffeo_circle d₁ h₁, Hom.ofDiffeo_circle d₂ h₂, Hom.ofDiffeo_circle d₃ h₃,
    Hom.id_tensor_id, Hom.id_comp, Hom.comp_id]

/-- The fusion product does not depend on the parametrisations of the boundary circles of the
pair of pants: the pair of pants with its two incoming circles read through `d₁`, `d₂` and its
outgoing circle read through `d₃`, three orientation-preserving diffeomorphisms of the circle,
gives the same product. -/
theorem fusionProduct_eq_map_relabel_pants
    (d₁ d₂ d₃ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (h₁ : circle.orientation.Preserves circle.orientation d₁)
    (h₂ : circle.orientation.Preserves circle.orientation d₂)
    (h₃ : circle.orientation.Preserves circle.orientation d₃) (x y : Z.obj circle) :
    Z.fusionProduct x y =
      (Z.map (X := circle ⊗ circle) (Y := circle)
        (Hom.mk ((pants.relabelIn (ClosedOrientedManifold.sumCongr d₁ d₂)
          (ClosedOrientedManifold.preserves_sumCongr h₁ h₂)).relabelOut d₃ h₃))).hom
        ((Functor.LaxMonoidal.μ Z.toFunctor circle circle).hom (x ⊗ₜ[k] y)) := by
  rw [mk_relabel_pants d₁ d₂ d₃ h₁ h₂ h₃]
  rfl

/-- The fusion product is commutative. -/
theorem fusionProduct_comm (x y : Z.obj circle) :
    Z.fusionProduct x y = Z.fusionProduct y x := by
  have h := LinearMap.congr_fun Z.circleMul_comp_comm (y ⊗ₜ[k] x)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h
  exact h

/-- The fusion product is associative. -/
theorem fusionProduct_assoc (x y z : Z.obj circle) :
    Z.fusionProduct (Z.fusionProduct x y) z = Z.fusionProduct x (Z.fusionProduct y z) :=
  LinearMap.congr_fun Z.circleMul_assoc ((x ⊗ₜ[k] y) ⊗ₜ[k] z)

/-- The image of the disc, a bordism from the empty manifold to the circle, is a left identity
element for the fusion product. -/
theorem fusionProduct_circleUnit_left (x : Z.obj circle) :
    Z.fusionProduct (Z.circleUnit 1) x = x :=
  (LinearMap.congr_fun Z.circleMul_comp_rTensor_circleUnit ((1 : k) ⊗ₜ[k] x)).trans
    (one_smul k x)

/-- The image of the disc is a right identity element for the fusion product. -/
theorem fusionProduct_circleUnit_right (x : Z.obj circle) :
    Z.fusionProduct x (Z.circleUnit 1) = x :=
  (LinearMap.congr_fun Z.circleMul_comp_lTensor_circleUnit (x ⊗ₜ[k] (1 : k))).trans
    (one_smul k x)

/-- The pairing `(x, y) ↦ ε (x × y)` of the fusion product with the image `ε` of the reversed
disc is invariant: `ε ((x × y) × z) = ε (x × (y × z))`. -/
theorem circleCounit_fusionProduct_assoc (x y z : Z.obj circle) :
    Z.circleCounit (Z.fusionProduct (Z.fusionProduct x y) z) =
      Z.circleCounit (Z.fusionProduct x (Z.fusionProduct y z)) :=
  congrArg Z.circleCounit (fusionProduct_assoc Z x y z)

/-- The pairing `(x, y) ↦ ε (x × y)` is non-degenerate: an element `x` with `ε (x × y) = 0` for
every `y` is zero.  This pairing is what identifies the circle space with its dual. -/
theorem eq_zero_of_circleCounit_fusionProduct_eq_zero (x : Z.obj circle)
    (h : ∀ y : Z.obj circle, Z.circleCounit (Z.fusionProduct x y) = 0) : x = 0 :=
  CircleAlgebraSanity.eq_zero_of_circleCounit_circleMul_eq_zero Z x h

/-- A morphism of theories preserves the fusion product: its component at the circle is
multiplicative. -/
theorem app_circle_fusionProduct {Z' : TQFT 1 (ModuleCat.{u} k)} (η : Z ⟶ Z')
    (x y : Z.obj circle) :
    (η.hom.hom.app circle).hom (Z.fusionProduct x y) =
      Z'.fusionProduct ((η.hom.hom.app circle).hom x) ((η.hom.hom.app circle).hom y) :=
  LinearMap.congr_fun (isHom_app_circle Z Z' η).map_mul (x ⊗ₜ[k] y)

end Laws

/-! ### Examples -/

/-- Gauge theory with a finite group.  Over every commutative ring `k` and for every finite
group `G` whose order is invertible in `k` there is a two-dimensional theory whose circle space
is the space of class functions on `G`, the centre of the group algebra `k[G]`, and whose
fusion product is convolution, the product of `k[G]`; the identity element is the delta
function at the identity of `G`. -/
theorem exists_fusionProduct_eq_convolution (k : Type u) [CommRing k] (G : Type u) [Group G]
    [Fintype G] [Invertible (Fintype.card G : k)] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k))
      (φ : Z.obj circle ≃ₗ[k] Subalgebra.center k (MonoidAlgebra k G)),
      (∀ x (g h : G), (φ x : MonoidAlgebra k G).coeff (h * g * h⁻¹) =
        (φ x : MonoidAlgebra k G).coeff g) ∧
      (∀ a : MonoidAlgebra k G, (∀ g h : G, a.coeff (h * g * h⁻¹) = a.coeff g) →
        ∃ x, (φ x : MonoidAlgebra k G) = a) ∧
      (∀ x y, (φ (Z.fusionProduct x y) : MonoidAlgebra k G) = φ x * φ y) ∧
      (φ (Z.circleUnit 1) : MonoidAlgebra k G) = MonoidAlgebra.single 1 1 := by
  obtain ⟨Z, φ, h₁, h₂, h₃, h₄, -⟩ := CircleAlgebraSanity.exists_tqft_groupAlgebra_center k G
  exact ⟨Z, φ, h₁, h₂, h₃, h₄⟩

/-- A semisimple example.  Over every commutative ring `k`, for every family `θ` of units
indexed by a finite set `ι`, there is a two-dimensional theory whose circle space is the
algebra of functions on `ι`, a product of copies of `k`, with the pointwise product as fusion
product: the indicator functions `e i` are orthogonal idempotents, and `ε (e i × e i)` is
`θ i`. -/
theorem exists_fusionProduct_eq_pointwise (k : Type u) [CommRing k] {ι : Type} [Fintype ι]
    [DecidableEq ι] (θ : ι → kˣ) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] (ι → k)),
      (∀ x y, φ (Z.fusionProduct x y) = φ x * φ y) ∧
      (∀ i, Z.fusionProduct (φ.symm (Pi.single i 1)) (φ.symm (Pi.single i 1)) =
        φ.symm (Pi.single i 1)) ∧
      (∀ i j, i ≠ j →
        Z.fusionProduct (φ.symm (Pi.single i 1)) (φ.symm (Pi.single j 1)) = 0) ∧
      ∀ i, Z.circleCounit
        (Z.fusionProduct (φ.symm (Pi.single i 1)) (φ.symm (Pi.single i 1))) = θ i := by
  obtain ⟨Z, φ, h₁, -, -, h₄, -⟩ := CircleAlgebraSanity.exists_tqft_weighted k θ
  have hii : ∀ i, Z.fusionProduct (φ.symm (Pi.single i 1)) (φ.symm (Pi.single i 1)) =
      φ.symm (Pi.single i 1) := fun i => by
    apply φ.injective
    rw [fusionProduct_apply, h₁, LinearEquiv.apply_symm_apply, ← Pi.single_mul, one_mul]
  refine ⟨Z, φ, h₁, hii, fun i j hij => ?_, fun i => ?_⟩
  · apply φ.injective
    rw [fusionProduct_apply, h₁, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      map_zero]
    funext l
    by_cases hl : l = i
    · subst hl
      simp [hij]
    · simp [Pi.single_apply, hl]
  · rw [hii, h₄]

/-- A theory that is not semisimple.  Over every commutative ring `k` there is a
two-dimensional theory whose circle space is the algebra `k[X]/(X²)` of dual numbers with the
product of the dual numbers as fusion product: writing `X` for the element that corresponds to
the generator, `X × X = 0`. -/
theorem exists_fusionProduct_dualNumber (k : Type u) [CommRing k] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] DualNumber k),
      (∀ x y, φ (Z.fusionProduct x y) = φ x * φ y) ∧
      Z.fusionProduct (φ.symm DualNumber.eps) (φ.symm DualNumber.eps) = 0 := by
  obtain ⟨Z, φ, h₁, -⟩ := CircleAlgebraSanity.exists_tqft_dualNumber k
  refine ⟨Z, φ, h₁, ?_⟩
  apply φ.injective
  rw [fusionProduct_apply, h₁, LinearEquiv.apply_symm_apply, map_zero, DualNumber.eps_mul_eps]

/-! ### What the fusion product is not -/

/-- The fusion product is not the map of the surface of genus one with two incoming circles
and one outgoing circle, a pair of pants with a handle: in a theory of the dual numbers over
the integers, the product of the identity element with itself is the identity element, while
the surface with a handle sends the pair to twice the generator. -/
theorem exists_fusionProduct_ne_circleMul_circleComul :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℤ)) (x y : Z.obj circle),
      Z.fusionProduct x y ≠ Z.circleMul (Z.circleComul (Z.fusionProduct x y)) := by
  obtain ⟨Z, φ, h₁, -, -, -, -, h₆⟩ := CircleAlgebraSanity.exists_tqft_dualNumber ℤ
  refine ⟨Z, φ.symm 1, φ.symm 1, fun h => ?_⟩
  have h11 : Z.fusionProduct (φ.symm 1) (φ.symm 1) = φ.symm 1 := by
    apply φ.injective
    rw [fusionProduct_apply, h₁, LinearEquiv.apply_symm_apply, mul_one]
  rw [h11] at h
  have h2 := congrArg (fun a => TrivSqZeroExt.fst (φ a)) h
  simp only [LinearEquiv.apply_symm_apply, h₆] at h2
  simp at h2

/-- The fusion product is not the map of the disconnected surface with the same boundary, a
cylinder together with a reversed disc, which sends `x ⊗ y` to `ε (y) x`: in a theory of the
dual numbers over the integers the product of the identity element with itself is the identity
element, not zero. -/
theorem exists_fusionProduct_ne_circleCounit_smul :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℤ)) (x y : Z.obj circle),
      Z.fusionProduct x y ≠ Z.circleCounit y • x := by
  obtain ⟨Z, φ, h₁, -, h₃, -⟩ := CircleAlgebraSanity.exists_tqft_dualNumber ℤ
  refine ⟨Z, φ.symm 1, φ.symm 1, fun h => ?_⟩
  have h11 : Z.fusionProduct (φ.symm 1) (φ.symm 1) = φ.symm 1 := by
    apply φ.injective
    rw [fusionProduct_apply, h₁, LinearEquiv.apply_symm_apply, mul_one]
  rw [h11, h₃, LinearEquiv.apply_symm_apply] at h
  have h2 := congrArg (fun a => TrivSqZeroExt.fst (φ a)) h
  simp at h2

end BordismB.FusionProductSanity
