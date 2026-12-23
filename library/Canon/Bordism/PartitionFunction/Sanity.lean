/-
Tests for the partition function of a closed manifold.
-/
import Canon.Bordism.PartitionFunction
import Canon.Bordism.TQFT.Sanity

/-!
# Tests for `Canon.Bordism.PartitionFunction`

The partition function of a closed manifold `W` in a theory `Z` is the one scalar by which the
value of `Z` on `W` multiplies the value of `Z` on the empty manifold, a module which the unit
isomorphism identifies with the scalars and which is of dimension one over a field.

Values: `1` on the empty manifold; `1` on every closed manifold in the trivial theory; the number
of colours on every connected closed manifold, such as the sphere, in the colouring theory, so
`2` and not `1` on the sphere for two colours.

Properties: closed manifolds which are diffeomorphic by an orientation-preserving diffeomorphism
have the same partition function; the partition function of a disjoint union of two closed
manifolds, which is a gluing of them along the empty manifold, is the product of their partition
functions; theories between which there is a morphism have the same partition functions; the
partition functions of a tensor product of two theories are the products.
-/

namespace BordismB.PartitionFunctionSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold TQFTSanity
open scoped Manifold ContDiff

universe u

variable {m : ℕ} {k : Type u} [CommRing k]

/-! ### The defining property -/

/-- The identification of the scalars with the value of a theory on the empty manifold, followed
by its inverse, fixes `1`. -/
theorem η_ε_one (Z : TQFT m (ModuleCat.{u} k)) :
    (η Z.toFunctor).hom ((ε Z.toFunctor).hom (1 : k)) = 1 :=
  congrArg (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => f.hom (1 : k))
    (Functor.Monoidal.ε_η Z.toFunctor)

/-- A theory sends a closed manifold to the multiplication by its partition function on the
value of the theory on the empty manifold. -/
theorem map_mk_apply (Z : TQFT m (ModuleCat.{u} k)) (W : BordismB (empty m) (empty m))
    (v : Z.obj (empty m)) :
    (Z.map (Hom.mk W : empty m ⟶ empty m)).hom v = Z.partitionFunction W • v := by
  obtain ⟨c, hc, -⟩ := existsUnique_map_mk_closed Z W
  have h : Z.partitionFunction W = c := by
    change (η Z.toFunctor).hom
      ((Z.map (Hom.mk W : empty m ⟶ empty m)).hom ((ε Z.toFunctor).hom (1 : k))) = c
    rw [hc, map_smul, η_ε_one, smul_eq_mul, mul_one]
  rw [h]
  exact hc v

/-- The partition function is the only scalar by which the value of the theory on the closed
manifold multiplies. -/
theorem eq_partitionFunction (Z : TQFT m (ModuleCat.{u} k)) (W : BordismB (empty m) (empty m))
    (c : k)
    (hc : ∀ v : Z.obj (empty m), (Z.map (Hom.mk W : empty m ⟶ empty m)).hom v = c • v) :
    c = Z.partitionFunction W :=
  (existsUnique_map_mk_closed Z W).unique hc (map_mk_apply Z W)

/-- Read through the identification of the value on the empty manifold with the scalars, the
value of a theory on a closed manifold is the multiplication by the partition function, a linear
map from the scalars to themselves. -/
theorem ε_map_mk_η_apply (Z : TQFT m (ModuleCat.{u} k)) (W : BordismB (empty m) (empty m))
    (a : k) :
    (ε Z.toFunctor ≫ Z.map (Hom.mk W : empty m ⟶ empty m) ≫ η Z.toFunctor).hom a =
      Z.partitionFunction W * a := by
  change (η Z.toFunctor).hom
    ((Z.map (Hom.mk W : empty m ⟶ empty m)).hom ((ε Z.toFunctor).hom a)) = _
  have ha : (ε Z.toFunctor).hom a = a • (ε Z.toFunctor).hom (1 : k) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [map_mk_apply, ha, map_smul, map_smul, η_ε_one, smul_eq_mul, smul_eq_mul, mul_one]

/-- Over a field, the value of a theory on the empty manifold is a vector space of dimension
one, on which the value of the theory on a closed manifold can only be a multiplication. -/
theorem finrank_obj_empty_eq_one {K : Type u} [Field K] (Z : TQFT m (ModuleCat.{u} K)) :
    Module.finrank K (Z.obj (empty m)) = 1 :=
  finrank_obj_empty Z

/-- The source's case, the complex numbers: a theory with values in complex vector spaces sends
a closed manifold to the multiplication by a complex number, its partition function. -/
theorem map_mk_apply_complex (Z : TQFT m (ModuleCat.{0} ℂ)) (W : BordismB (empty m) (empty m))
    (v : Z.obj (empty m)) :
    (Z.map (Hom.mk W : empty m ⟶ empty m)).hom v = (Z.partitionFunction W : ℂ) • v :=
  map_mk_apply Z W v

/-! ### Closed manifolds -/

/-- A bordism from the empty manifold to itself is a closed manifold: it has no boundary. -/
theorem boundary_eq_empty (W : BordismB (empty m) (empty m)) :
    (𝓡∂ (m + 1)).boundary W.carrier = ∅ := by
  rw [W.boundary_eq]
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-! ### Values -/

/-- The partition function of the empty manifold, the cylinder over the empty manifold, is
`1`. -/
theorem partitionFunction_cylinder_empty (Z : TQFT m (ModuleCat.{u} k)) :
    Z.partitionFunction (cylinder (empty m)) = 1 := by
  refine (eq_partitionFunction Z _ 1 fun v => ?_).symm
  rw [map_mk_cylinder, one_smul]
  rfl

/-- Closed manifolds which are equivalent as bordisms have the same partition function. -/
theorem partitionFunction_eq_of_equiv (Z : TQFT m (ModuleCat.{u} k))
    {W W' : BordismB (empty m) (empty m)} (h : W.Equiv W') :
    Z.partitionFunction W = Z.partitionFunction W' := by
  refine eq_partitionFunction Z W' _ fun v => ?_
  rw [← map_mk_eq_of_equiv Z h]
  exact map_mk_apply Z W v

/-- Closed oriented manifolds which are diffeomorphic by an orientation-preserving
diffeomorphism have the same partition function. -/
theorem partitionFunction_ofClosed_eq_of_diffeomorph (Z : TQFT m (ModuleCat.{u} k))
    {X X' : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    [BoundarylessManifold (𝓡∂ (m + 1)) X] [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X'] [IsManifold (𝓡∂ (m + 1)) ∞ X']
    [BoundarylessManifold (𝓡∂ (m + 1)) X'] (o : Manifold.Orientation (𝓡∂ (m + 1)) X)
    (o' : Manifold.Orientation (𝓡∂ (m + 1)) X')
    (φ : X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X') (hφ : o.Preserves o' φ) :
    Z.partitionFunction (ofClosed X o : BordismB (empty m) (empty m)) =
      Z.partitionFunction (ofClosed X' o' : BordismB (empty m) (empty m)) :=
  partitionFunction_eq_of_equiv Z
    ⟨φ, hφ, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- Two closed manifolds without points are equivalent as bordisms. -/
theorem equiv_of_isEmpty (W W' : BordismB (empty m) (empty m)) [IsEmpty W.carrier]
    [IsEmpty W'.carrier] : W.Equiv W' :=
  ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
     contMDiff_toFun := fun x => isEmptyElim x
     contMDiff_invFun := fun x => isEmptyElim x }, fun x => isEmptyElim x,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩

/-- The partition function of a closed manifold without points is `1`. -/
theorem partitionFunction_of_isEmpty (Z : TQFT m (ModuleCat.{u} k))
    (W : BordismB (empty m) (empty m)) [IsEmpty W.carrier] : Z.partitionFunction W = 1 := by
  have := isEmpty_cylinder_empty m
  rw [partitionFunction_eq_of_equiv Z (equiv_of_isEmpty W (cylinder (empty m))),
    partitionFunction_cylinder_empty]

/-- The partition function of the empty bordism is `1`. -/
theorem partitionFunction_emptyBordism (Z : TQFT m (ModuleCat.{u} k)) :
    Z.partitionFunction (emptyBordism (empty m) (empty m)) = 1 :=
  partitionFunction_of_isEmpty Z _

/-! ### Disjoint unions -/

/-- A gluing of two closed manifolds along the empty manifold is their disjoint union: the two
inclusions are injective, their ranges cover the gluing, and the ranges are disjoint. -/
theorem isGluing_closed {W₁ W₂ X : BordismB (empty m) (empty m)} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Function.Injective j₁ ∧ Function.Injective j₂ ∧ Set.range j₁ ∪ Set.range j₂ = Set.univ ∧
      Disjoint (Set.range j₁) (Set.range j₂) := by
  refine ⟨h.2.1.1, h.2.1.2, h.2.2.1.1, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨w₁, rfl⟩ ⟨w₂, h₂⟩
  obtain ⟨y, -⟩ := (h.2.2.1.2 w₁ w₂).1 h₂.symm
  exact isEmptyElim y

/-- If the class of a closed manifold is the composite of the classes of two closed manifolds,
its partition function is the product of their partition functions. -/
theorem partitionFunction_of_comp (Z : TQFT m (ModuleCat.{u} k))
    {W₁ W₂ X : BordismB (empty m) (empty m)} (h : (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk X) :
    Z.partitionFunction X = Z.partitionFunction W₁ * Z.partitionFunction W₂ := by
  have hmap : Z.map (Hom.mk X : empty m ⟶ empty m) =
      Z.map (Hom.mk W₁ : empty m ⟶ empty m) ≫ Z.map (Hom.mk W₂ : empty m ⟶ empty m) := by
    rw [← Z.map_comp]
    exact congrArg Z.map h.symm
  refine (eq_partitionFunction Z X _ fun v => ?_).symm
  rw [hmap]
  change (Z.map (Hom.mk W₂ : empty m ⟶ empty m)).hom
    ((Z.map (Hom.mk W₁ : empty m ⟶ empty m)).hom v) = _
  rw [map_mk_apply, map_mk_apply, smul_smul, mul_comm]

/-- The partition function of a disjoint union of two closed manifolds, a gluing of them along
the empty manifold, is the product of their partition functions. -/
theorem partitionFunction_of_isGluing (Z : TQFT m (ModuleCat.{u} k))
    {W₁ W₂ X : BordismB (empty m) (empty m)} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    Z.partitionFunction X = Z.partitionFunction W₁ * Z.partitionFunction W₂ :=
  partitionFunction_of_comp Z (Hom.mk_comp_mk_eq_of_isGluing h)

/-- The partition function of the glued bordism of two closed manifolds is the product of their
partition functions. -/
theorem partitionFunction_glue (Z : TQFT m (ModuleCat.{u} k))
    (W₁ W₂ : BordismB (empty m) (empty m)) :
    Z.partitionFunction (glue W₁ W₂) = Z.partitionFunction W₁ * Z.partitionFunction W₂ :=
  partitionFunction_of_isGluing Z (isGluing_glue W₁ W₂)

/-! ### Examples -/

/-- In the trivial theory every closed manifold has the partition function `1`. -/
theorem partitionFunction_trivial (W : BordismB (empty m) (empty m)) :
    (trivial m (ModuleCat.{u} k)).partitionFunction W = 1 := by
  refine (eq_partitionFunction _ W 1 fun v => ?_).symm
  rw [trivial_map, one_smul]
  rfl

section Colouring

variable (k) (κ : Type) [Finite κ]

/-- In the colouring theory the partition function of a connected closed manifold is the number
of colours. -/
theorem partitionFunction_colouringTQFT (X : BordismB (empty m) (empty m))
    [ConnectedSpace X.carrier] :
    (colouringTQFT k κ m).partitionFunction X = (Nat.card κ : k) :=
  (eq_partitionFunction _ X _ fun v => colouringTQFT_map_mk_closed k κ X v).symm

/-- In the colouring theory the partition function of the sphere is the number of colours. -/
theorem partitionFunction_colouringTQFT_sphere :
    (colouringTQFT k κ m).partitionFunction (sphere m) = (Nat.card κ : k) :=
  have := connectedSpace_sphere m
  partitionFunction_colouringTQFT k κ (sphere m)

/-- In the colouring theory the partition function of the disjoint union of two spheres is the
square of the number of colours. -/
theorem partitionFunction_colouringTQFT_glue_sphere :
    (colouringTQFT k κ m).partitionFunction (glue (sphere m) (sphere m)) =
      (Nat.card κ : k) * (Nat.card κ : k) := by
  rw [partitionFunction_glue, partitionFunction_colouringTQFT_sphere]

end Colouring

/-- With two colours and rational scalars the partition function of the sphere is `2`. -/
theorem partitionFunction_colouringTQFT_two_sphere (m : ℕ) :
    (colouringTQFT ℚ (Fin 2) m).partitionFunction (sphere m) = 2 := by
  rw [partitionFunction_colouringTQFT_sphere, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- The partition function is not constant: with two colours the sphere and the empty manifold
have different partition functions. -/
theorem partitionFunction_sphere_ne_emptyBordism (m : ℕ) :
    (colouringTQFT ℚ (Fin 2) m).partitionFunction (sphere m) ≠
      (colouringTQFT ℚ (Fin 2) m).partitionFunction (emptyBordism (empty m) (empty m)) := by
  rw [partitionFunction_colouringTQFT_two_sphere, partitionFunction_emptyBordism]
  norm_num

/-- The partition function depends on the theory: on the sphere the colouring theory with two
colours and the trivial theory differ. -/
theorem partitionFunction_colouringTQFT_ne_trivial (m : ℕ) :
    (colouringTQFT ℚ (Fin 2) m).partitionFunction (sphere m) ≠
      (trivial m (ModuleCat.{0} ℚ)).partitionFunction (sphere m) := by
  rw [partitionFunction_colouringTQFT_two_sphere, partitionFunction_trivial]
  norm_num

/-! ### Morphisms and tensor products of theories -/

/-- Two theories between which there is a morphism have the same partition functions. -/
theorem partitionFunction_eq_of_hom {Z Z' : TQFT m (ModuleCat.{u} k)} (f : Z ⟶ Z')
    (W : BordismB (empty m) (empty m)) : Z.partitionFunction W = Z'.partitionFunction W := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Z.obj (empty m) →ₗ[k] Z'.obj (empty m),
      φ = (f.hom.hom.app (empty m)).hom := ⟨_, rfl⟩
  have h1 : φ ((ε Z.toFunctor).hom (1 : k)) = (ε Z'.toFunctor).hom (1 : k) := by
    rw [hφ]
    exact congrArg (fun g : 𝟙_ (ModuleCat.{u} k) ⟶ Z'.obj (empty m) => g.hom (1 : k))
      (hom_unit f)
  have h2 : φ ((Z.map (Hom.mk W : empty m ⟶ empty m)).hom ((ε Z.toFunctor).hom (1 : k))) =
      (Z'.map (Hom.mk W : empty m ⟶ empty m)).hom (φ ((ε Z.toFunctor).hom (1 : k))) := by
    rw [hφ]
    exact congrArg (fun g : Z.obj (empty m) ⟶ Z'.obj (empty m) =>
      g.hom ((ε Z.toFunctor).hom (1 : k))) (hom_naturality f W)
  rw [map_mk_apply, map_smul, h1, map_mk_apply] at h2
  have h3 := congrArg (η Z'.toFunctor).hom h2
  rwa [map_smul, map_smul, η_ε_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h3

/-- The partition functions of the tensor product of two theories are the products of their
partition functions. -/
theorem partitionFunction_tensorProduct (Z Z' : TQFT m (ModuleCat.{u} k))
    (W : BordismB (empty m) (empty m)) :
    (tensorProduct Z Z').partitionFunction W = Z.partitionFunction W * Z'.partitionFunction W :=
  (eq_partitionFunction _ W _ fun t =>
    tensorProduct_map_mk_closed Z Z' W _ _ (map_mk_apply Z W) (map_mk_apply Z' W) t).symm

end BordismB.PartitionFunctionSanity
