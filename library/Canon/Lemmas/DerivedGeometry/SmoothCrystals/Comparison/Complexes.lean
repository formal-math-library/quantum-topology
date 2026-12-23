import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Points
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The crystal of a complex of modules over the differential operators

At a classical point `A` a complex of `D_R`-modules `L` gives the complex `A ⊗_R L`, and along a
map of points and a map of complexes the transport composed with the map, semilinearly and
strictly functorially.

## Main definitions

* `DerivedGeometry.SmoothCrystals.fibreComplex z L`: the complex `A ⊗_R L`;
* `DerivedGeometry.SmoothCrystals.fibreMap g u`: the semilinear map of these complexes.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- A module over the operators as a module over functions. -/
@[implicit_reducible]
def functionsModule (M : ModuleCat.{u} (differentialOperators k R)) : Module R M :=
  Module.compHom M (mulOperator (k := k) (A := R)).toRingHom

attribute [local instance] functionsModule

/-- Functions act through multiplication operators. -/
theorem mulOperator_smul (M : ModuleCat.{u} (differentialOperators k R)) (r : R) (m : M) :
    (mulOperator r : differentialOperators k R) • m = r • m :=
  rfl

/-- A linear map over the operators as a linear map over functions. -/
def functionsMap {M N : ModuleCat.{u} (differentialOperators k R)} (f : M ⟶ N) : M →ₗ[R] N where
  toFun := f.hom
  map_add' := map_add f.hom
  map_smul' r m := f.hom.map_smul (mulOperator (k := k) r) m

@[simp]
theorem functionsMap_apply {M N : ModuleCat.{u} (differentialOperators k R)} (f : M ⟶ N) (m : M) :
    functionsMap f m = f.hom m :=
  rfl

variable (z : ClassicalPoint k R)

/-- The differential of the fibre of a complex. -/
def fibreDifferential (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
    (i j : ℤ) : z.alg ⊗[R] L.X i →ₗ[z.alg] z.alg ⊗[R] L.X j :=
  (functionsMap (L.d i j)).baseChange z.alg

theorem fibreDifferential_tmul (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)
    (i j : ℤ) (a : z.alg) (m : L.X i) :
    fibreDifferential z L i j (a ⊗ₜ[R] m) = a ⊗ₜ[R] (L.d i j).hom m :=
  rfl

/-- The complex `A ⊗_R L` at a point with algebra `A`. -/
@[simps]
def fibreComplex (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    CochainComplex (ModuleCat.{u} z.alg) ℤ where
  X i := ModuleCat.of z.alg (z.alg ⊗[R] L.X i)
  d i j := ModuleCat.ofHom (fibreDifferential z L i j)
  shape i j h := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show fibreDifferential z L i j x = 0
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul a m =>
      rw [fibreDifferential_tmul, L.shape i j h]
      exact TensorProduct.tmul_zero _ a)
  d_comp_d' i j l _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    show fibreDifferential z L j l (fibreDifferential z L i j x) = 0
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul a m =>
      rw [fibreDifferential_tmul, fibreDifferential_tmul,
        show (L.d j l).hom ((L.d i j).hom m) = 0 from
          congrArg (fun f => f.hom m) (L.d_comp_d i j l)]
      exact TensorProduct.tmul_zero _ a)

variable [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
variable {z} {w v : ClassicalPoint k R}

/-- The semilinear map of fibres along a map of points and a map of modules. -/
def fibreHom (g : z ⟶ w) {M N : ModuleCat.{u} (differentialOperators k R)} (u : M ⟶ N) :
    z.alg ⊗[R] M →ₛₗ[g.toAlgHom.toRingHom] w.alg ⊗[R] N :=
  ((functionsMap u).baseChange w.alg).comp
    (transport M (mulOperator_smul M) g.toAlgHom g.finiteOrder)

theorem fibreHom_apply (g : z ⟶ w) {M N : ModuleCat.{u} (differentialOperators k R)} (u : M ⟶ N)
    (x : z.alg ⊗[R] M) :
    fibreHom g u x = LinearMap.lTensor w.alg (functionsMap u)
      (transport M (mulOperator_smul M) g.toAlgHom g.finiteOrder x) :=
  rfl

/-- The identities give the identity. -/
theorem fibreHom_id (M : ModuleCat.{u} (differentialOperators k R)) (x : z.alg ⊗[R] M) :
    fibreHom (𝟙 z) (𝟙 M) x = x := by
  rw [fibreHom_apply, show functionsMap (𝟙 M) = LinearMap.id from rfl, LinearMap.lTensor_id_apply]
  exact transport_refl M (mulOperator_smul M) (A := z.alg) algebraMap_mem_operators x

/-- The maps of fibres compose. -/
theorem fibreHom_comp (g : z ⟶ w) (h : w ⟶ v)
    {M N P : ModuleCat.{u} (differentialOperators k R)} (u : M ⟶ N) (u' : N ⟶ P)
    (x : z.alg ⊗[R] M) :
    fibreHom (g ≫ h) (u ≫ u') x = fibreHom h u' (fibreHom g u x) := by
  rw [fibreHom_apply, fibreHom_apply, fibreHom_apply,
    show functionsMap (u ≫ u') = (functionsMap u').comp (functionsMap u) from rfl,
    LinearMap.lTensor_comp_apply,
    transport_lTensor M (mulOperator_smul M) N (mulOperator_smul N) h.toAlgHom h.finiteOrder
      (functionsMap u) (fun P m => u.hom.map_smul P m)]
  exact congrArg (fun y => LinearMap.lTensor v.alg (functionsMap u')
    (LinearMap.lTensor v.alg (functionsMap u) y))
      (transport_transport M (mulOperator_smul M) h.toAlgHom h.finiteOrder g.toAlgHom
        g.finiteOrder (g ≫ h).finiteOrder x).symm

variable {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}

/-- The semilinear map of the fibre complexes. -/
def fibreMap (g : z ⟶ w) (u : L ⟶ L') (n : ℤ) :
    (fibreComplex z L).X n →ₛₗ[g.toAlgHom.toRingHom] (fibreComplex w L').X n :=
  fibreHom g (u.f n)

/-- The map of fibre complexes commutes with the differentials. -/
theorem fibreMap_d (g : z ⟶ w) (u : L ⟶ L') (n n' : ℤ) (x : (fibreComplex z L).X n) :
    fibreMap g u n' (((fibreComplex z L).d n n').hom x) =
      ((fibreComplex w L').d n n').hom (fibreMap g u n x) := by
  show LinearMap.lTensor w.alg (functionsMap (u.f n'))
      (transport (L.X n') (mulOperator_smul _) g.toAlgHom g.finiteOrder
        (LinearMap.lTensor z.alg (functionsMap (L.d n n')) x)) =
    LinearMap.lTensor w.alg (functionsMap (L'.d n n')) (LinearMap.lTensor w.alg
      (functionsMap (u.f n))
      (transport (L.X n) (mulOperator_smul _) g.toAlgHom g.finiteOrder x))
  refine (congrArg (LinearMap.lTensor w.alg (functionsMap (u.f n')))
    (transport_lTensor (L.X n) (mulOperator_smul _) (L.X n') (mulOperator_smul _) g.toAlgHom
      g.finiteOrder (functionsMap (L.d n n')) (fun P m => (L.d n n').hom.map_smul P m) x)).trans ?_
  refine (LinearMap.lTensor_comp_apply _ _ _ _).symm.trans
    (Eq.trans ?_ (LinearMap.lTensor_comp_apply _ _ _ _))
  refine LinearMap.congr_fun (congrArg (LinearMap.lTensor w.alg) ?_) _
  exact LinearMap.ext fun m => congrArg (fun f => f.hom m) (u.comm n n').symm

end DerivedGeometry.SmoothCrystals
