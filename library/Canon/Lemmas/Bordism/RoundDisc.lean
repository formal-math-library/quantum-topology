/-
The round disc: the disc of the bordism category read over the unit circle of the Euclidean plane.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.ElementaryCount
import Canon.Lemmas.Bordism.EuclideanPlane
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Surface.CircleSphere
import Canon.Lemmas.Topology.UnitInterval

/-!
# The round disc

The bordism category of dimension two is built over the circle of complex numbers
(`BordismB.circle`), with the disc and the pair of pants modelled in the complex plane.  The
sphere `S¹` of `BordismB.ClosedOrientedManifold.sphere` is the unit circle of the Euclidean plane.
This file carries the disc, the cap and the pair of pants over to `S¹`, along the
identification `z ↦ (Re z, Im z)`.

## Main definitions

* `BordismB.circleSphereDiffeo`: the identification of the circle with the sphere `S¹`, an
  orientation-preserving diffeomorphism, and `BordismB.circleSphereIso`, the isomorphism of the
  bordism category that it gives.
* `BordismB.roundDisc`, `BordismB.roundDiscVal`: the disc as a bordism from the empty manifold to
  `S¹`, and its embedding in the Euclidean plane, onto the closed unit disc, with a radial
  collar.
* `BordismB.roundPants`: the class of the pair of pants over `S¹`.

## Main results

* `BordismB.isSmoothDomain_roundDiscVal`, `BordismB.preserves_roundDiscVal`,
  `BordismB.range_roundDiscVal`, `BordismB.roundDiscVal_outCollar`: the model of the round disc.
* `BordismB.mk_roundDisc_whiskerRight_comp_roundPants`,
  `BordismB.whiskerLeft_mk_roundDisc_comp_roundPants`, `BordismB.braiding_hom_comp_roundPants`:
  the unit laws and commutativity over `S¹`.
* `BordismB.comp_ne_id_sphere_one`: the identity of `S¹` does not factor through the empty
  manifold.
* `BordismB.mk_disc_comp_mk_cap_comp_self_ne`: two closed spheres are not one closed sphere.
* `BordismB.roundDiscWithSphere`: the round disc together with a closed sphere, which is not
  connected.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V']

/-- A smooth domain of a vector space, followed by a continuous linear equivalence onto another
vector space, is a smooth domain of that space. -/
theorem IsSmoothDomain.comp_continuousLinearEquiv {ι : W → V} (h : IsSmoothDomain I ι)
    (L : V ≃L[ℝ] V') : IsSmoothDomain I (L ∘ ι) where
  injective := L.injective.comp h.injective
  contMDiff := L.contDiff.contMDiff.comp h.contMDiff
  lift := by
    intro E' _ _ H' _ J X _ _ f x hf
    refine h.lift J f x ?_
    have h2 : ContMDiffAt J 𝓘(ℝ, V) ∞ (L.symm ∘ (L ∘ ι) ∘ f) x :=
      L.symm.contDiff.contMDiff.contMDiffAt.comp x hf
    have h3 : L.symm ∘ (L ∘ ι) ∘ f = ι ∘ f := by
      funext y
      simp
    rwa [h3] at h2

end Manifold

namespace BordismB

/-- The complex number of absolute value one with real part `p 0` and imaginary part `p 1`, for
a point `p` of the unit circle of the plane. -/
def spherePointCircle (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : Circle :=
  ⟨Complex.orthonormalBasisOneI.repr.symm (p : EuclideanSpace ℝ (Fin 2)), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 p.2⟩

/-- The point `(Re z, Im z)` of the plane is the image of `z` under the standard identification
of the complex plane with the Euclidean plane. -/
theorem coe_circlePoint (z : Circle) :
    (Manifold.circlePoint z : EuclideanSpace ℝ (Fin 2)) =
      Complex.orthonormalBasisOneI.repr (z : ℂ) := by
  ext i
  fin_cases i <;> simp [Manifold.circlePoint, Complex.orthonormalBasisOneI_repr_apply]

/-- The complex number attached to a point of the unit circle of the plane, read in the complex
plane. -/
theorem coe_spherePointCircle (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (spherePointCircle p : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm (p : EuclideanSpace ℝ (Fin 2)) :=
  rfl

/-- Passing from the circle of complex numbers to the unit circle of the plane and back is the
identity. -/
theorem spherePointCircle_circlePoint (z : Circle) :
    spherePointCircle (Manifold.circlePoint z) = z := by
  apply Circle.ext
  rw [coe_spherePointCircle, coe_circlePoint, LinearIsometryEquiv.symm_apply_apply]

/-- Passing from the unit circle of the plane to the circle of complex numbers and back is the
identity. -/
theorem circlePoint_spherePointCircle (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Manifold.circlePoint (spherePointCircle p) = p := by
  apply Subtype.ext
  rw [coe_circlePoint, coe_spherePointCircle, LinearIsometryEquiv.apply_symm_apply]

/-- The map `z ↦ (Re z, Im z)` from the circle of complex numbers to the unit circle of the plane
is smooth. -/
theorem contMDiff_circlePoint_top : ContMDiff (𝓡 1) (𝓡 1) ∞ Manifold.circlePoint := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : Circle => Complex.orthonormalBasisOneI.repr (z : ℂ)) :=
    Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe
  have hmem : ∀ z : Circle, Complex.orthonormalBasisOneI.repr (z : ℂ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact Circle.norm_coe z
  have h2 := h1.codRestrict_sphere (n := 1) hmem
  have heq : Manifold.circlePoint = Set.codRestrict
      (fun z : Circle => Complex.orthonormalBasisOneI.repr (z : ℂ)) _ hmem := by
    funext z
    exact Subtype.ext (coe_circlePoint z)
  rw [heq]
  exact h2

/-- The map from the unit circle of the plane to the circle of complex numbers is smooth. -/
theorem contMDiff_spherePointCircle : ContMDiff (𝓡 1) (𝓡 1) ∞ spherePointCircle := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        Complex.orthonormalBasisOneI.repr.symm (p : EuclideanSpace ℝ (Fin 2))) :=
    Complex.orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 1))
  have hmem : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Complex.orthonormalBasisOneI.repr.symm (p : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.sphere (0 : ℂ) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 p.2
  exact h1.codRestrict_sphere (n := 1) hmem

/-- The identification of the circle of complex numbers with the unit circle of the plane as a
diffeomorphism. -/
def circleSphereDiffeo :
    circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (ClosedOrientedManifold.sphere 1).carrier where
  toFun := Manifold.circlePoint
  invFun := spherePointCircle
  left_inv := spherePointCircle_circlePoint
  right_inv := circlePoint_spherePointCircle
  contMDiff_toFun := contMDiff_circlePoint_top
  contMDiff_invFun := contMDiff_spherePointCircle


/-- The identification of the circle of complex numbers with the unit circle of the plane carries
the counterclockwise orientation to the standard orientation of the sphere `S¹`. -/
theorem preserves_circleSphereDiffeo :
    circle.orientation.Preserves (ClosedOrientedManifold.sphere 1).orientation
      circleSphereDiffeo :=
  Surface.preserves_circlePoint

/-- The round disc: the disc of the bordism category with its boundary circle read as the unit
circle of the Euclidean plane, a bordism from the empty manifold to the sphere `S¹`. -/
def roundDisc : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.sphere 1) :=
  disc.relabelOut circleSphereDiffeo preserves_circleSphereDiffeo

/-- The embedding of the round disc in the Euclidean plane: a standard planar model of the disc
followed by `z ↦ (Re z, Im z)`. -/
def roundDiscVal : roundDisc.carrier → EuclideanSpace ℝ (Fin 2) :=
  fun x => Complex.orthonormalBasisOneI.repr (Classical.choose disc_spec x)

/-- The embedding of the round disc realises it as a smooth domain of the Euclidean plane. -/
theorem isSmoothDomain_roundDiscVal : Manifold.IsSmoothDomain (𝓡∂ 2) roundDiscVal :=
  (Classical.choose_spec disc_spec).1.isSmoothDomain.comp_continuousLinearEquiv
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The embedding of the round disc in the Euclidean plane preserves orientation. -/
theorem preserves_roundDiscVal :
    roundDisc.orientation.Preserves (Manifold.Orientation.euclidean 2) roundDiscVal := by
  intro x
  have h₀ := (Classical.choose_spec disc_spec).1
  exact Manifold.Orientation.PreservesAt.comp (preserves_complexToEuclidean _) (h₀.preserves x)
    ((Complex.orthonormalBasisOneI.repr.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    (h₀.2.1.mdifferentiableAt (by simp))

/-- The image of the round disc in the Euclidean plane is the closed unit disc. -/
theorem range_roundDiscVal : Set.range roundDiscVal = Metric.closedBall 0 1 := by
  have h₀ := (Classical.choose_spec disc_spec).2.1
  have : Set.range roundDiscVal =
      Complex.orthonormalBasisOneI.repr '' Set.range (Classical.choose disc_spec) := by
    rw [← Set.range_comp]
    rfl
  rw [this, h₀, LinearIsometryEquiv.image_closedBall, map_zero]

/-- The collar of the round disc is radial: the point at height `t` over the point `z` of the
unit circle goes to `(1 - arctan t / π) z`. -/
theorem roundDiscVal_outCollar (t : EuclideanHalfSpace 1)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    roundDiscVal (roundDisc.outCollar (t, z)) =
      (1 - Real.arctan (t.1 0) / Real.pi) • (z : EuclideanSpace ℝ (Fin 2)) := by
  have h₀ : Classical.choose disc_spec (disc.outCollar (t, spherePointCircle z)) =
      ((1 - Real.arctan (t.1 0) / Real.pi : ℝ) : ℂ) * (spherePointCircle z : ℂ) :=
    (Classical.choose_spec disc_spec).2.2 (t, spherePointCircle z)
  refine (congrArg Complex.orthonormalBasisOneI.repr h₀).trans ?_
  rw [coe_spherePointCircle, ← Complex.real_smul, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

open CategoryTheory MonoidalCategory

/-- The isomorphism of the bordism category between the circle of complex numbers and the
sphere `S¹`, attached to the identification `z ↦ (Re z, Im z)`. -/
def circleSphereIso : circle ≅ ClosedOrientedManifold.sphere 1 :=
  ClosedOrientedManifold.isoOfDiffeo circleSphereDiffeo preserves_circleSphereDiffeo

/-- The class of the round disc is the class of the disc followed by the identification of the
circle with the sphere `S¹`. -/
theorem mk_roundDisc :
    (Hom.mk roundDisc : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) =
      (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ circleSphereIso.hom :=
  (Hom.mk_comp_ofDiffeo disc circleSphereDiffeo preserves_circleSphereDiffeo).symm

/-- The reversed round disc is the cap with its incoming circle read as the unit circle of the
Euclidean plane. -/
theorem reverse_roundDisc :
    roundDisc.reverse = cap.relabelIn circleSphereDiffeo.symm
      preserves_circleSphereDiffeo.diffeomorph_symm :=
  rfl

/-- The class of the reversed round disc is the identification of the sphere `S¹` with the
circle followed by the class of the cap. -/
theorem mk_reverse_roundDisc :
    (Hom.mk roundDisc.reverse : ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1)) =
      circleSphereIso.inv ≫ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) := by
  rw [reverse_roundDisc]
  exact (Hom.ofDiffeo_comp_mk cap circleSphereDiffeo.symm
    preserves_circleSphereDiffeo.diffeomorph_symm).symm

/-- The class of the pair of pants over the sphere `S¹`. -/
def roundPants : ClosedOrientedManifold.sphere 1 ⊗ ClosedOrientedManifold.sphere 1 ⟶
    ClosedOrientedManifold.sphere 1 :=
  (circleSphereIso.inv ⊗ₘ circleSphereIso.inv) ≫
    (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ circleSphereIso.hom

/-- The unit law over `S¹`: the round disc glued into the first leg of the pair of pants gives
the cylinder. -/
theorem mk_roundDisc_whiskerRight_comp_roundPants :
    ((Hom.mk roundDisc : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) ▷
      ClosedOrientedManifold.sphere 1) ≫ roundPants =
      (λ_ (ClosedOrientedManifold.sphere 1)).hom := by
  have h := mk_disc_whiskerRight_comp_mk_pants
  rw [mk_roundDisc, roundPants]
  calc (((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ circleSphereIso.hom) ▷
        ClosedOrientedManifold.sphere 1) ≫ (circleSphereIso.inv ⊗ₘ circleSphereIso.inv) ≫
          (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ circleSphereIso.hom
      = (𝟙_ (ClosedOrientedManifold 1) ◁ circleSphereIso.inv) ≫
          (((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ▷ circle) ≫
            (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫ circleSphereIso.hom := by
        simp [tensorHom_def, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
    _ = (λ_ (ClosedOrientedManifold.sphere 1)).hom := by
        rw [h]
        simp

/-- Commutativity over `S¹`: exchanging the two legs of the pair of pants does not change its
class. -/
theorem braiding_hom_comp_roundPants :
    (β_ (ClosedOrientedManifold.sphere 1) (ClosedOrientedManifold.sphere 1)).hom ≫ roundPants =
      roundPants := by
  have h := braiding_hom_comp_mk_pants
  rw [roundPants, ← BraidedCategory.braiding_naturality_assoc, reassoc_of% h]

/-- The right unit law over `S¹`: the round disc glued into the second leg of the pair of pants
gives the cylinder. -/
theorem whiskerLeft_mk_roundDisc_comp_roundPants :
    (ClosedOrientedManifold.sphere 1 ◁
      (Hom.mk roundDisc : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1)) ≫
        roundPants = (ρ_ (ClosedOrientedManifold.sphere 1)).hom := by
  have h := whiskerLeft_mk_disc_comp_mk_pants
  rw [mk_roundDisc, roundPants]
  calc (ClosedOrientedManifold.sphere 1 ◁
          ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ circleSphereIso.hom)) ≫
        (circleSphereIso.inv ⊗ₘ circleSphereIso.inv) ≫
          (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ circleSphereIso.hom
      = (circleSphereIso.inv ▷ 𝟙_ (ClosedOrientedManifold 1)) ≫
          ((circle ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) ≫
            (Hom.mk pants : circle ⊗ circle ⟶ circle)) ≫ circleSphereIso.hom := by
        simp [tensorHom_def', whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
    _ = (ρ_ (ClosedOrientedManifold.sphere 1)).hom := by
        rw [h]
        simp

/-- The sphere `S¹` is connected. -/
theorem ClosedOrientedManifold.connectedSpace_sphere_one :
    ConnectedSpace (ClosedOrientedManifold.sphere 1).carrier := by
  have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) := by
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_cast
  exact isConnected_iff_connectedSpace.1 h

/-- The identity cobordism of the sphere `S¹` does not factor through the empty manifold: a
field theory whose value on the circle has dimension two sends the identity to a map of rank
two and any composite through the empty manifold to a map of rank at most one. -/
theorem comp_ne_id_sphere_one
    (u : ClosedOrientedManifold.sphere 1 ⟶ 𝟙_ (ClosedOrientedManifold 1))
    (v : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) :
    u ≫ v ≠ 𝟙 (ClosedOrientedManifold.sphere 1) := by
  intro h
  obtain ⟨Z, hZ⟩ := TQFT.exists_finrank_obj_circle_eq_two
  have h1 : Module.finrank ℚ (Z.obj (ClosedOrientedManifold.sphere 1)) = 2 := by
    rw [← TQFT.finrank_obj_eq_of_iso Z circleSphereIso, hZ]
  have h2 := TQFT.finrank_obj_unit Z
  have hmap : Z.map u ≫ Z.map v = 𝟙 _ := by rw [← Z.map_comp, h, Z.map_id]
  have hinj : Function.Injective (Z.map u).hom := by
    intro x y hxy
    have hx := congrArg (fun g => g.hom x) hmap
    have hy := congrArg (fun g => g.hom y) hmap
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      at hx hy
    rw [← hx, ← hy, hxy]
  have := TQFT.finite_obj Z (𝟙_ (ClosedOrientedManifold 1))
  have h3 := LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- The round disc has a point. -/
theorem nonempty_roundDisc : Nonempty roundDisc.carrier :=
  ⟨roundDisc.outCollar (Manifold.halfLineMk 0, Manifold.circlePoint 1)⟩

/-- The round disc together with a closed sphere `S²`: a bordism from the empty manifold to the
sphere `S¹` with two components. -/
def roundDiscWithSphere :
    BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.sphere 1) :=
  ((roundDisc.sum (sphere 1)).relabelOut
    (ClosedOrientedManifold.sumEmpty (ClosedOrientedManifold.sphere 1))
    (ClosedOrientedManifold.preserves_sumEmpty (ClosedOrientedManifold.sphere 1))).relabelIn
      (ClosedOrientedManifold.sumEmpty (ClosedOrientedManifold.empty 1)).symm
      (fun x => isEmptyElim x)

/-- The round disc together with a closed sphere is not connected. -/
theorem not_connectedSpace_roundDiscWithSphere : ¬ ConnectedSpace roundDiscWithSphere.carrier := by
  have := nonempty_roundDisc
  exact not_connectedSpace_sum roundDisc.carrier (sphere 1).carrier

section SphereClass

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Two closed spheres are not one closed sphere: the class of the sphere `S²`, the disc closed
by the cap, is not idempotent.  The field theory of the functions on a set with two elements
sends it to multiplication by `2`. -/
theorem mk_disc_comp_mk_cap_comp_self_ne :
    (Hom.mk disc ≫ Hom.mk cap :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫
      (Hom.mk disc ≫ Hom.mk cap :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≠
      (Hom.mk disc ≫ Hom.mk cap :
        𝟙_ (ClosedOrientedManifold 1) ⟶ 𝟙_ (ClosedOrientedManifold 1)) := by
  intro h
  obtain ⟨Z, φ, -, hunit, hcounit, -⟩ := TQFT.exists_basis_weighted ℚ (ι := Fin 2) fun _ => 1
  have h2 : Z.circleCounit (Z.circleUnit 1) = 2 := by
    rw [hunit, map_sum]
    simp [hcounit]
  have hZ := congrArg (fun f => (Z.map f).hom (((ε Z.toFunctor).hom : ℚ →ₗ[ℚ] _) 1)) h
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hZ
  have hηε : ∀ y, ((ε Z.toFunctor).hom : ℚ →ₗ[ℚ] _) (((η Z.toFunctor).hom : _ →ₗ[ℚ] ℚ) y) = y := by
    intro y
    exact congrArg (fun f => f.hom y) (Functor.Monoidal.η_ε Z.toFunctor)
  have key : Z.circleCounit (Z.circleUnit (Z.circleCounit (Z.circleUnit 1))) =
      Z.circleCounit (Z.circleUnit 1) := by
    unfold TQFT.circleCounit TQFT.circleUnit
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hηε]
    exact congrArg _ hZ
  rw [h2] at key
  have h3 : Z.circleUnit (2 : ℚ) = (2 : ℚ) • Z.circleUnit 1 := by
    rw [← map_smul]; simp
  rw [h3, map_smul, h2] at key
  norm_num at key

end SphereClass

/-- The round disc closed by its reverse is the disc closed by the cap, the class of the sphere
`S²`. -/
theorem mk_roundDisc_comp_mk_reverse_roundDisc :
    (CategoryStruct.comp (obj := ClosedOrientedManifold 1) (X := 𝟙_ (ClosedOrientedManifold 1))
        (Y := ClosedOrientedManifold.sphere 1) (Z := 𝟙_ (ClosedOrientedManifold 1))
        (Hom.mk roundDisc) (Hom.mk roundDisc.reverse)) =
      CategoryStruct.comp (obj := ClosedOrientedManifold 1) (X := 𝟙_ (ClosedOrientedManifold 1))
        (Y := circle) (Z := 𝟙_ (ClosedOrientedManifold 1)) (Hom.mk disc) (Hom.mk cap) := by
  rw [mk_roundDisc, mk_reverse_roundDisc]
  simp

/-- The class of the sphere `S²`, the round disc closed by its reverse, is not idempotent. -/
theorem mk_roundDisc_comp_mk_reverse_roundDisc_comp_self_ne :
    CategoryStruct.comp (obj := ClosedOrientedManifold 1)
        (CategoryStruct.comp (obj := ClosedOrientedManifold 1)
          (X := 𝟙_ (ClosedOrientedManifold 1)) (Y := ClosedOrientedManifold.sphere 1)
          (Z := 𝟙_ (ClosedOrientedManifold 1)) (Hom.mk roundDisc) (Hom.mk roundDisc.reverse))
        (CategoryStruct.comp (obj := ClosedOrientedManifold 1)
          (X := 𝟙_ (ClosedOrientedManifold 1)) (Y := ClosedOrientedManifold.sphere 1)
          (Z := 𝟙_ (ClosedOrientedManifold 1)) (Hom.mk roundDisc) (Hom.mk roundDisc.reverse)) ≠
      CategoryStruct.comp (obj := ClosedOrientedManifold 1)
        (X := 𝟙_ (ClosedOrientedManifold 1)) (Y := ClosedOrientedManifold.sphere 1)
        (Z := 𝟙_ (ClosedOrientedManifold 1)) (Hom.mk roundDisc) (Hom.mk roundDisc.reverse) := by
  rw [mk_roundDisc_comp_mk_reverse_roundDisc]
  exact mk_disc_comp_mk_cap_comp_self_ne

end BordismB
