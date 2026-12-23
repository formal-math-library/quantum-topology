/-
Tests for the vacuum expectation value of a closed manifold.
-/
import Canon.Bordism.VacuumExpectation
import Canon.Bordism.PartitionFunction.Sanity
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for `Canon.Bordism.VacuumExpectation`

The vacuum expectation value of a closed manifold `W` in a field theory `Φ`, a functor on the
bordism category whose value on the empty manifold is identified with the scalars, is the one
scalar `c` with `Φ(W) v = c • v` for every `v` in the value of `Φ` on the empty manifold.

The defining equation holds for every functor, determines the scalar and does not depend on the
identification.  For a topological quantum field theory, identified by its unit isomorphism, it
is `BordismB.TQFT.partitionFunction`, and it is the trace of `Φ(W)`.

Values: `1` on the empty manifold; `1` on every closed manifold for a constant functor and in
the trivial theory; the number of colours on the sphere in the colouring theory, so `2` and not
`1` for two colours, the complex number `3` for three colours and complex scalars, and `4` on
two spheres for two colours.

Properties: invariance under orientation-preserving diffeomorphisms; the value on a disjoint
union is the product of the values; theories between which there is a morphism have the same
values; the values of a tensor product of two theories are the products.
-/

namespace BordismB.VacuumExpectationSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold TQFTSanity
open scoped Manifold ContDiff

universe u

variable {m : ℕ} {k : Type u} [CommRing k]

/-! ### The defining equation -/

/-- A field theory sends a closed manifold to the multiplication by its vacuum expectation
value on the value of the theory on the empty manifold. -/
theorem map_mk_apply (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (empty m)) (W : BordismB (empty m) (empty m))
    (v : Φ.obj (empty m)) :
    (Φ.map (Hom.mk W : empty m ⟶ empty m)).hom v = vacuumExpectation Φ e W • v := by
  have he : ∀ w : Φ.obj (empty m), e.hom.hom (e.inv.hom w) = w := fun w =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) w
  have hz : ∀ z : k, e.hom.hom z = z • e.hom.hom (1 : k) := fun z => by
    rw [← map_smul, smul_eq_mul, mul_one]
  have h1 : (Φ.map (Hom.mk W : empty m ⟶ empty m)).hom (e.hom.hom (1 : k)) =
      vacuumExpectation Φ e W • e.hom.hom (1 : k) := by
    rw [← hz]
    exact (he _).symm
  rw [← he v, hz (e.inv.hom v), map_smul, h1, smul_comm]

/-- The defining equation determines the scalar. -/
theorem eq_vacuumExpectation (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (empty m)) (W : BordismB (empty m) (empty m)) (c : k)
    (hc : ∀ v : Φ.obj (empty m), (Φ.map (Hom.mk W : empty m ⟶ empty m)).hom v = c • v) :
    c = vacuumExpectation Φ e W := by
  have he : e.inv.hom (e.hom.hom (1 : k)) = 1 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) 1
  change c = e.inv.hom ((Φ.map (Hom.mk W : empty m ⟶ empty m)).hom (e.hom.hom (1 : k)))
  rw [hc, map_smul, he, smul_eq_mul, mul_one]

/-- The vacuum expectation value does not depend on the identification of the value on the
empty manifold with the scalars. -/
theorem vacuumExpectation_eq_of_iso (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e e' : ModuleCat.of k k ≅ Φ.obj (empty m)) (W : BordismB (empty m) (empty m)) :
    vacuumExpectation Φ e W = vacuumExpectation Φ e' W :=
  eq_vacuumExpectation Φ e' W _ (map_mk_apply Φ e W)

/-- Read through the identification of the value on the empty manifold with the scalars, the
value of a field theory on a closed manifold is the multiplication by the vacuum expectation
value, a linear map from the scalars to themselves: the source's `Φ_M(z) = Z(M) z`. -/
theorem hom_map_mk_inv_apply (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (empty m)) (W : BordismB (empty m) (empty m)) (z : k) :
    (e.hom ≫ Φ.map (Hom.mk W : empty m ⟶ empty m) ≫ e.inv).hom z =
      vacuumExpectation Φ e W * z := by
  change e.inv.hom ((Φ.map (Hom.mk W : empty m ⟶ empty m)).hom (e.hom.hom z)) = _
  rw [map_mk_apply Φ e W, map_smul, smul_eq_mul]
  exact congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) z)

/-- For a topological quantum field theory, identified with the scalars on the empty manifold
by its unit isomorphism, the vacuum expectation value is the partition function of
`Canon.Bordism.PartitionFunction`. -/
theorem vacuumExpectation_eq_partitionFunction (Z : TQFT m (ModuleCat.{u} k))
    (W : BordismB (empty m) (empty m)) :
    vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor) W = Z.partitionFunction W :=
  rfl

/-- The source's case, the complex numbers: a topological theory with values in complex vector
spaces sends a closed manifold to the multiplication by a complex number on a space of
dimension one. -/
theorem map_mk_apply_complex (Z : TQFT m (ModuleCat.{0} ℂ)) (W : BordismB (empty m) (empty m)) :
    Module.finrank ℂ (Z.obj (empty m)) = 1 ∧ ∀ v : Z.obj (empty m),
      (Z.map (Hom.mk W : empty m ⟶ empty m)).hom v =
        (vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor) W : ℂ) • v :=
  ⟨finrank_obj_empty Z, map_mk_apply Z.toFunctor _ W⟩

/-- Over a field the vacuum expectation value is the trace of the value of the theory on the
closed manifold. -/
theorem vacuumExpectation_eq_trace {K : Type u} [Field K]
    (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} K)
    (e : ModuleCat.of K K ≅ Φ.obj (empty m)) (W : BordismB (empty m) (empty m)) :
    vacuumExpectation Φ e W =
      LinearMap.trace K (Φ.obj (empty m)) (Φ.map (Hom.mk W : empty m ⟶ empty m)).hom := by
  have h : (Φ.map (Hom.mk W : empty m ⟶ empty m)).hom =
      vacuumExpectation Φ e W • (LinearMap.id : Φ.obj (empty m) →ₗ[K] Φ.obj (empty m)) :=
    LinearMap.ext fun v => map_mk_apply Φ e W v
  have hrank : Module.finrank K (Φ.obj (empty m)) = 1 :=
    e.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  have : Module.Finite K (Φ.obj (empty m)) :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact one_pos)
  rw [h, map_smul, LinearMap.trace_id, hrank, Nat.cast_one, smul_eq_mul, mul_one]

/-! ### Values -/

/-- The vacuum expectation value of the empty manifold, the cylinder over the empty manifold,
is `1`, in every field theory. -/
theorem vacuumExpectation_cylinder_empty (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (empty m)) :
    vacuumExpectation Φ e (cylinder (empty m)) = 1 := by
  refine (eq_vacuumExpectation Φ e _ 1 fun v => ?_).symm
  rw [one_smul]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Φ.map_id (empty m))) v

/-- A constant functor with value the scalars is a field theory in which every closed manifold
has the vacuum expectation value `1`; no monoidal structure is used. -/
theorem vacuumExpectation_const (W : BordismB (empty m) (empty m)) :
    vacuumExpectation ((Functor.const (ClosedOrientedManifold m)).obj (ModuleCat.of k k))
      (Iso.refl _) W = 1 :=
  rfl

/-- The vacuum expectation value of the empty bordism is `1` in a topological theory. -/
theorem vacuumExpectation_emptyBordism (Z : TQFT m (ModuleCat.{u} k)) :
    vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor)
      (emptyBordism (empty m) (empty m)) = 1 :=
  PartitionFunctionSanity.partitionFunction_emptyBordism Z

/-- In the trivial theory every closed manifold has the vacuum expectation value `1`. -/
theorem vacuumExpectation_trivial (W : BordismB (empty m) (empty m)) :
    vacuumExpectation (trivial m (ModuleCat.{u} k)).toFunctor
      (Functor.Monoidal.εIso (trivial m (ModuleCat.{u} k)).toFunctor) W = 1 := by
  refine (eq_vacuumExpectation _ _ W 1 fun v => ?_).symm
  rw [one_smul]
  rfl

/-- In the colouring theory the vacuum expectation value of a connected closed manifold is the
number of colours. -/
theorem vacuumExpectation_colouringTQFT (κ : Type) [Finite κ] (X : BordismB (empty m) (empty m))
    [ConnectedSpace X.carrier] :
    vacuumExpectation (colouringTQFT k κ m).toFunctor
      (Functor.Monoidal.εIso (colouringTQFT k κ m).toFunctor) X = (Nat.card κ : k) :=
  (eq_vacuumExpectation _ _ X _ fun v => colouringTQFT_map_mk_closed k κ X v).symm

/-- With two colours and rational scalars the vacuum expectation value of the sphere is `2`. -/
theorem vacuumExpectation_colouringTQFT_two_sphere (m : ℕ) :
    vacuumExpectation (colouringTQFT ℚ (Fin 2) m).toFunctor
      (Functor.Monoidal.εIso (colouringTQFT ℚ (Fin 2) m).toFunctor) (sphere m) = 2 := by
  have := connectedSpace_sphere m
  rw [vacuumExpectation_colouringTQFT, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- The source's scalars: with three colours and complex scalars the vacuum expectation value of
the sphere is the complex number `3`. -/
theorem vacuumExpectation_colouringTQFT_three_sphere_complex (m : ℕ) :
    vacuumExpectation (colouringTQFT ℂ (Fin 3) m).toFunctor
      (Functor.Monoidal.εIso (colouringTQFT ℂ (Fin 3) m).toFunctor) (sphere m) = 3 := by
  have := connectedSpace_sphere m
  rw [vacuumExpectation_colouringTQFT, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- The vacuum expectation value is not constant: with two colours the sphere and the empty
manifold have different values. -/
theorem vacuumExpectation_sphere_ne_emptyBordism (m : ℕ) :
    vacuumExpectation (colouringTQFT ℚ (Fin 2) m).toFunctor
        (Functor.Monoidal.εIso (colouringTQFT ℚ (Fin 2) m).toFunctor) (sphere m) ≠
      vacuumExpectation (colouringTQFT ℚ (Fin 2) m).toFunctor
        (Functor.Monoidal.εIso (colouringTQFT ℚ (Fin 2) m).toFunctor)
        (emptyBordism (empty m) (empty m)) := by
  rw [vacuumExpectation_colouringTQFT_two_sphere, vacuumExpectation_emptyBordism]
  norm_num

/-- The vacuum expectation value depends on the theory: on the sphere the colouring theory with
two colours and the trivial theory differ. -/
theorem vacuumExpectation_colouringTQFT_ne_trivial (m : ℕ) :
    vacuumExpectation (colouringTQFT ℚ (Fin 2) m).toFunctor
        (Functor.Monoidal.εIso (colouringTQFT ℚ (Fin 2) m).toFunctor) (sphere m) ≠
      vacuumExpectation (trivial m (ModuleCat.{0} ℚ)).toFunctor
        (Functor.Monoidal.εIso (trivial m (ModuleCat.{0} ℚ)).toFunctor) (sphere m) := by
  rw [vacuumExpectation_colouringTQFT_two_sphere, vacuumExpectation_trivial]
  norm_num

/-! ### Properties -/

/-- Closed manifolds which are equivalent as bordisms have the same vacuum expectation value. -/
theorem vacuumExpectation_eq_of_equiv (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (empty m)) {W W' : BordismB (empty m) (empty m)}
    (h : W.Equiv W') : vacuumExpectation Φ e W = vacuumExpectation Φ e W' := by
  refine eq_vacuumExpectation Φ e W' _ fun v => ?_
  rw [← show Φ.map (Hom.mk W : empty m ⟶ empty m) = Φ.map (Hom.mk W' : empty m ⟶ empty m) from
    congrArg Φ.map (Hom.mk_eq_mk h)]
  exact map_mk_apply Φ e W v

/-- Closed oriented manifolds which are diffeomorphic by an orientation-preserving
diffeomorphism have the same vacuum expectation value. -/
theorem vacuumExpectation_ofClosed_eq_of_diffeomorph (Z : TQFT m (ModuleCat.{u} k))
    {X X' : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    [BoundarylessManifold (𝓡∂ (m + 1)) X] [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X'] [IsManifold (𝓡∂ (m + 1)) ∞ X']
    [BoundarylessManifold (𝓡∂ (m + 1)) X'] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (o' : Manifold.Orientation (𝓡∂ (m + 1)) X')
    (φ : X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X') (hφ : o.Preserves o' φ) :
    vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor)
        (ofClosed X o : BordismB (empty m) (empty m)) =
      vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor)
        (ofClosed X' o' : BordismB (empty m) (empty m)) :=
  PartitionFunctionSanity.partitionFunction_ofClosed_eq_of_diffeomorph Z o o' φ hφ

/-- If the class of a closed manifold is the composite of the classes of two closed manifolds,
its vacuum expectation value is the product of theirs: the composite of two multiplications is
the multiplication by the product. -/
theorem vacuumExpectation_of_comp (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (empty m)) {W₁ W₂ X : BordismB (empty m) (empty m)}
    (h : (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk X) :
    vacuumExpectation Φ e X = vacuumExpectation Φ e W₁ * vacuumExpectation Φ e W₂ := by
  have hmap : Φ.map (Hom.mk X : empty m ⟶ empty m) =
      Φ.map (Hom.mk W₁ : empty m ⟶ empty m) ≫ Φ.map (Hom.mk W₂ : empty m ⟶ empty m) := by
    rw [← Φ.map_comp]
    exact congrArg Φ.map h.symm
  refine (eq_vacuumExpectation Φ e X _ fun v => ?_).symm
  rw [hmap]
  change (Φ.map (Hom.mk W₂ : empty m ⟶ empty m)).hom
    ((Φ.map (Hom.mk W₁ : empty m ⟶ empty m)).hom v) = _
  rw [map_mk_apply Φ e W₂, map_mk_apply Φ e W₁, smul_smul, mul_comm]

/-- The vacuum expectation value of the disjoint union of two closed manifolds, their glued
bordism along the empty manifold, is the product of their vacuum expectation values. -/
theorem vacuumExpectation_glue (Φ : ClosedOrientedManifold m ⥤ ModuleCat.{u} k)
    (e : ModuleCat.of k k ≅ Φ.obj (empty m)) (W₁ W₂ : BordismB (empty m) (empty m)) :
    vacuumExpectation Φ e (glue W₁ W₂) = vacuumExpectation Φ e W₁ * vacuumExpectation Φ e W₂ :=
  vacuumExpectation_of_comp Φ e (Hom.mk_comp_mk_eq_of_isGluing (isGluing_glue W₁ W₂))

/-- With two colours and rational scalars the vacuum expectation value of two spheres is `4`. -/
theorem vacuumExpectation_colouringTQFT_two_glue_sphere (m : ℕ) :
    vacuumExpectation (colouringTQFT ℚ (Fin 2) m).toFunctor
      (Functor.Monoidal.εIso (colouringTQFT ℚ (Fin 2) m).toFunctor)
      (glue (sphere m) (sphere m)) = 4 := by
  rw [vacuumExpectation_glue, vacuumExpectation_colouringTQFT_two_sphere]
  norm_num

/-- Two topological theories between which there is a morphism have the same vacuum expectation
values. -/
theorem vacuumExpectation_eq_of_hom {Z Z' : TQFT m (ModuleCat.{u} k)} (f : Z ⟶ Z')
    (W : BordismB (empty m) (empty m)) :
    vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor) W =
      vacuumExpectation Z'.toFunctor (Functor.Monoidal.εIso Z'.toFunctor) W :=
  PartitionFunctionSanity.partitionFunction_eq_of_hom f W

/-- The vacuum expectation values of the tensor product of two topological theories are the
products of their vacuum expectation values. -/
theorem vacuumExpectation_tensorProduct (Z Z' : TQFT m (ModuleCat.{u} k))
    (W : BordismB (empty m) (empty m)) :
    vacuumExpectation (tensorProduct Z Z').toFunctor
        (Functor.Monoidal.εIso (tensorProduct Z Z').toFunctor) W =
      vacuumExpectation Z.toFunctor (Functor.Monoidal.εIso Z.toFunctor) W *
        vacuumExpectation Z'.toFunctor (Functor.Monoidal.εIso Z'.toFunctor) W :=
  (eq_vacuumExpectation _ _ W _ fun t =>
    tensorProduct_map_mk_closed Z Z' W _ _ (map_mk_apply Z.toFunctor _ W)
      (map_mk_apply Z'.toFunctor _ W) t).symm

end BordismB.VacuumExpectationSanity
