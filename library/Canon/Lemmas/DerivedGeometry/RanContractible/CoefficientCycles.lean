import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Cycles of a complex with coefficients in a dg algebra

For a semifree module `W` over the ground ring the base change to a dg algebra `T` is natural in
`T`: the combinations of generators of `W` with coefficients in `T`. Its homogeneous parts and its
cycles are functors from dg algebras to modules over the ground ring.

## Main definitions

* `DerivedGeometry.RanContractible.chainMap`: functoriality in the algebra.
* `DerivedGeometry.RanContractible.chainD`: the differential.
* `DerivedGeometry.RanContractible.cycleComplex`: boundaries inside cycles, as a short complex of
  functors.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry.RanContractible

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

variable {k : Type u} [CommRing k] (W : SemifreeModule (groundAlgebra k).obj)

/-- The base change of `W` to a dg algebra. -/
abbrev coefficients (T : CommDGAlgCat.{u} k) : SemifreeModule T.obj :=
  W.baseChange (fromGround T).hom

/-- The combinations of generators of `W` with coefficients in a dg algebra. -/
abbrev Chain (T : CommDGAlgCat.{u} k) : Type u :=
  W.basis →₀ T.obj.carrier

variable {T T' T'' : CommDGAlgCat.{u} k}

/-- Functoriality in the algebra. -/
def chainMap (f : T ⟶ T') : Chain W T →ₗ[k] Chain W T' :=
  Finsupp.mapRange.linearMap f.hom.toAlgHom.toLinearMap

theorem chainMap_apply (f : T ⟶ T') (x : Chain W T) (i : W.basis) :
    chainMap W f x i = f.hom.toAlgHom (x i) :=
  rfl

theorem chainMap_id (x : Chain W T) : chainMap W (𝟙 T) x = x :=
  Finsupp.ext fun _ => rfl

theorem chainMap_comp (f : T ⟶ T') (g : T' ⟶ T'') (x : Chain W T) :
    chainMap W (f ≫ g) x = chainMap W g (chainMap W f x) :=
  Finsupp.ext fun _ => rfl

/-- The functoriality is semilinear. -/
theorem chainMap_smul (f : T ⟶ T') (a : T.obj.carrier) (x : Chain W T) :
    chainMap W f (a • x) = f.hom.toAlgHom a • chainMap W f x :=
  Finsupp.ext fun i => map_mul f.hom.toAlgHom a (x i)

variable (T) in
/-- The differential. -/
def chainD : Chain W T →ₗ[k] Chain W T where
  toFun := SemifreeModule.extendD T.obj (coefficients W T).differential
  map_add' := map_add _
  map_smul' c x := by
    show SemifreeModule.extendD T.obj _ (c • x) = c • SemifreeModule.extendD T.obj _ x
    have h₀ : algebraMap k T.obj.carrier c ∈ T.obj.deg 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (SetLike.one_mem_graded T.obj.deg)
    have h₁ : T.obj.d (algebraMap k T.obj.carrier c) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, DGAlgCat.d_unit, smul_zero]
    refine (congrArg _ (algebraMap_smul T.obj.carrier c x).symm).trans
      ((SemifreeModule.extendD_smul _ _ _).trans ?_)
    rw [h₁, Twist.twist_apply h₀, Int.negOnePow_zero, Units.val_one, one_smul]
    exact (congrArg (· + _) (zero_smul T.obj.carrier x)).trans
      ((zero_add _).trans (algebraMap_smul _ _ _))

theorem chainD_apply (x : Chain W T) :
    chainD W T x = SemifreeModule.extendD T.obj (coefficients W T).differential x :=
  rfl

theorem chainD_chainD (x : Chain W T) : chainD W T (chainD W T x) = 0 :=
  (coefficients W T).extendD_extendD x

theorem chainD_smul (a : T.obj.carrier) (x : Chain W T) :
    chainD W T (a • x) = T.obj.d a • x + Twist.twist T.obj a • chainD W T x :=
  SemifreeModule.extendD_smul _ a x

/-- The functoriality commutes with the differential. -/
theorem chainMap_chainD (f : T ⟶ T') (x : Chain W T) :
    chainMap W f (chainD W T x) = chainD W T' (chainMap W f x) :=
  W.baseChangeMap_d (φ := (fromGround T).hom) (ψ := (fromGround T').hom) f.hom
    (congrArg InducedCategory.Hom.hom (groundAlgebra_hom_ext (fromGround T ≫ f) (fromGround T'))) x

variable (T) in
/-- The combinations of degree `m`. -/
def chainDeg (m : ℤ) : Submodule k (Chain W T) where
  carrier := {x | ∀ i, x i ∈ T.obj.deg (m - W.degree i)}
  add_mem' hx hy i := add_mem (hx i) (hy i)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hx i := Submodule.smul_mem _ c (hx i)

theorem chainMap_mem (f : T ⟶ T') {m : ℤ} {x : Chain W T} (hx : x ∈ chainDeg W T m) :
    chainMap W f x ∈ chainDeg W T' m :=
  fun i => f.hom.map_mem (hx i)

theorem chainD_mem {m : ℤ} {x : Chain W T} (hx : x ∈ chainDeg W T m) :
    chainD W T x ∈ chainDeg W T (m - 1) :=
  (coefficients W T).extendD_mem (n := m) hx

theorem smul_mem_chainDeg {m n : ℤ} {a : T.obj.carrier} (ha : a ∈ T.obj.deg n) {x : Chain W T}
    (hx : x ∈ chainDeg W T m) : a • x ∈ chainDeg W T (n + m) :=
  fun i => (coefficients W T).toDGModule.smul_mem ha (show x ∈ _ from hx) i

variable (T) in
/-- The cycles of degree `m`. -/
def chainCycles (m : ℤ) : Submodule k (Chain W T) :=
  chainDeg W T m ⊓ LinearMap.ker (chainD W T)

theorem mem_chainCycles {m : ℤ} {x : Chain W T} :
    x ∈ chainCycles W T m ↔ x ∈ chainDeg W T m ∧ chainD W T x = 0 :=
  Iff.rfl

theorem chainMap_mem_cycles (f : T ⟶ T') {m : ℤ} {x : Chain W T} (hx : x ∈ chainCycles W T m) :
    chainMap W f x ∈ chainCycles W T' m :=
  ⟨chainMap_mem W f hx.1, show chainD W T' _ = 0 by
    rw [← chainMap_chainD, show chainD W T x = 0 from hx.2, map_zero]⟩

theorem chainD_mem_cycles {m : ℤ} {x : Chain W T} (hx : x ∈ chainDeg W T (m + 1)) :
    chainD W T x ∈ chainCycles W T m :=
  ⟨by simpa using chainD_mem W hx, chainD_chainD W x⟩

/-- The combinations of degree `m`, as a functor of the algebra. -/
def chainFunctor (m : ℤ) : CommDGAlgCat.{u} k ⥤ ModuleCat.{u} k where
  obj T := ModuleCat.of k (chainDeg W T m)
  map f := ModuleCat.ofHom ((chainMap W f).restrict fun _ => chainMap_mem W f)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (chainMap_id W x.1))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (chainMap_comp W f g x.1))

/-- The cycles of degree `m`, as a functor of the algebra. -/
def cycleFunctor (m : ℤ) : CommDGAlgCat.{u} k ⥤ ModuleCat.{u} k where
  obj T := ModuleCat.of k (chainCycles W T m)
  map f := ModuleCat.ofHom ((chainMap W f).restrict fun _ => chainMap_mem_cycles W f)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (chainMap_id W x.1))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (chainMap_comp W f g x.1))

/-- The differential into the cycles, natural in the algebra. -/
def chainBoundary (m : ℤ) : chainFunctor W (m + 1) ⟶ cycleFunctor W m where
  app T := ModuleCat.ofHom
    (((chainD W T).comp (chainDeg W T (m + 1)).subtype).codRestrict _
      fun x => chainD_mem_cycles W x.2)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (chainMap_chainD W f x.1).symm)

/-- Boundaries inside cycles: its homology is the homology with coefficients in degree `m`. -/
def cycleComplex (m : ℤ) : ShortComplex (CommDGAlgCat.{u} k ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (chainBoundary W m) (0 : cycleFunctor W m ⟶ cycleFunctor W m) comp_zero

end DerivedGeometry.RanContractible

end
