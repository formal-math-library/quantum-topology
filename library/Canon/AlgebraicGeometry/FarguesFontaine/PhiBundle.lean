import Canon.AlgebraicGeometry.FarguesFontaine.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The category of vector bundles on the Fargues–Fontaine curve

The curve is the quotient of a space `Y` by its Frobenius, so a vector bundle on it is a finite
projective module over the functions `R` on `Y` with a Frobenius-semilinear automorphism, a
`φ`-module. This file makes the `φ`-modules over a ring `R` with an automorphism `σ` a symmetric
monoidal category, linear over every ring `E` that `σ` fixes.
-/

universe w u

open CategoryTheory MonoidalCategory TensorProduct FarguesFontaine

noncomputable section

namespace ComplementaryLemmas

section Tensor

variable {R : Type u} [CommRing R] {σ : R ≃+* R} {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The tensor product of two semilinear automorphisms. -/
def semilinearTensor (f : M ≃+ M) (hf : ∀ (a : R) x, f (a • x) = σ a • f x) (g : N ≃+ N)
    (hg : ∀ (a : R) y, g (a • y) = σ a • g y) : M ⊗[R] N ≃+ M ⊗[R] N :=
  letI : RingHomInvPair (σ : R →+* R) (σ.symm : R →+* R) := .of_ringEquiv σ
  letI : RingHomInvPair (σ.symm : R →+* R) (σ : R →+* R) := .of_ringEquiv_symm σ
  (TensorProduct.congr ({ f with map_smul' := hf } : M ≃ₛₗ[(σ : R →+* R)] M)
    ({ g with map_smul' := hg } : N ≃ₛₗ[(σ : R →+* R)] N)).toAddEquiv

/-- The tensor product of two `φ`-modules, on which Frobenius acts through both factors. -/
def phiTensor (m : PhiModule σ M) (n : PhiModule σ N) : PhiModule σ (M ⊗[R] N) :=
  have := m.finite
  have := n.finite
  have := m.projective
  have := n.projective
  { finite := inferInstance
    projective := inferInstance
    frob := semilinearTensor m.frob m.frob_smul n.frob n.frob_smul
    frob_smul := fun a x => by
      induction x using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul x y =>
        change m.frob (a • x) ⊗ₜ n.frob y = σ a • (m.frob x ⊗ₜ n.frob y)
        rw [m.frob_smul, smul_tmul'] }

@[simp] theorem phiTensor_frob_tmul (m : PhiModule σ M) (n : PhiModule σ N) (x : M) (y : N) :
    (phiTensor m n).frob (x ⊗ₜ y) = m.frob x ⊗ₜ n.frob y := rfl

end Tensor

variable {E : Type w} [CommRing E] {R : Type u} [CommRing R] [Algebra E R]

/-- A `φ`-module over the `E`-algebra `R` with the automorphism `σ`: a finite projective
`R`-module with a `σ`-semilinear automorphism. -/
def PhiBundle (σ : R ≃ₐ[E] R) : Type (u + 1) := Σ M : ModuleCat.{u} R, PhiModule σ.toRingEquiv M

namespace PhiBundle

variable {σ : R ≃ₐ[E] R}

/-- The bundle of a module with the structure of a `φ`-module. -/
abbrev of (M : Type u) [AddCommGroup M] [Module R M] (m : PhiModule σ.toRingEquiv M) :
    PhiBundle σ := ⟨ModuleCat.of R M, m⟩

/-- The underlying module. -/
abbrev carrier (M : PhiBundle σ) : Type u := M.1

/-- The `φ`-module structure of the underlying module. -/
def phi (M : PhiBundle σ) : PhiModule σ.toRingEquiv M.carrier := M.2

instance instFinite (M : PhiBundle σ) : Module.Finite R M.carrier := M.phi.finite

instance instProjective (M : PhiBundle σ) : Module.Projective R M.carrier := M.phi.projective

/-- The maps of `R`-modules form an `E`-module through `E → R`. -/
local instance homModule (M N : PhiBundle σ) : Module E (M.carrier →ₗ[R] N.carrier) :=
  Module.compHom _ (algebraMap E R)

/-- The `R`-linear maps that commute with Frobenius. -/
def homs (M N : PhiBundle σ) : Submodule E (M.carrier →ₗ[R] N.carrier) where
  carrier := {f | ∀ x, f (M.phi.frob x) = N.phi.frob (f x)}
  add_mem' hf hg x := by simp only [LinearMap.add_apply, hf x, hg x, map_add]
  zero_mem' x := by simp only [LinearMap.zero_apply, map_zero]
  smul_mem' c f hf x := by
    change algebraMap E R c • f (M.phi.frob x) = N.phi.frob (algebraMap E R c • f x)
    rw [hf, N.phi.frob_smul]
    exact congrArg (· • N.phi.frob (f x)) (σ.commutes c).symm

instance : Category (PhiBundle σ) where
  Hom M N := homs M N
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun x => by
    rw [LinearMap.comp_apply, f.2, g.2, LinearMap.comp_apply]⟩

/-- The linear map of a morphism of `φ`-modules. -/
def Hom.toLinearMap {M N : PhiBundle σ} (f : M ⟶ N) : M.carrier →ₗ[R] N.carrier := f.1

theorem hom_ext {M N : PhiBundle σ} {f g : M ⟶ N} (h : Hom.toLinearMap f = Hom.toLinearMap g) :
    f = g := Subtype.ext h

instance : Preadditive (PhiBundle σ) where
  homGroup M N := inferInstanceAs (AddCommGroup (homs M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

instance : Linear E (PhiBundle σ) where
  homModule M N := inferInstanceAs (Module E (homs M N))
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

variable (σ) in
/-- The functor taking a `φ`-module to its underlying module. -/
def forget : PhiBundle σ ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R M.carrier
  map f := ModuleCat.ofHom (Hom.toLinearMap f)

instance : (forget σ).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-- The isomorphism of `φ`-modules given by a linear equivalence that commutes with Frobenius. -/
def isoOfLinearEquiv {M N : PhiBundle σ} (e : M.carrier ≃ₗ[R] N.carrier)
    (he : ∀ x, e (M.phi.frob x) = N.phi.frob (e x)) : M ≅ N where
  hom := ⟨e.toLinearMap, he⟩
  inv := ⟨e.symm.toLinearMap, fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]⟩
  hom_inv_id := hom_ext e.symm_comp
  inv_hom_id := hom_ext e.comp_symm

/-- The tensor product of two `φ`-modules. -/
abbrev tensor (M N : PhiBundle σ) : PhiBundle σ :=
  .of (M.carrier ⊗[R] N.carrier) (phiTensor M.phi N.phi)

variable (σ) in
/-- The unit: the ring `R` with the Frobenius `σ`. -/
abbrev unit : PhiBundle σ :=
  .of R
    { finite := inferInstance
      projective := inferInstance
      frob := σ.toRingEquiv.toAddEquiv
      frob_smul := fun a x => map_mul σ a x }

/-- A linear map out of a tensor product commutes with Frobenius if it does so on the products of
elements. -/
theorem mem_homs_tensor {M N P : PhiBundle σ} {f : M.carrier ⊗[R] N.carrier →ₗ[R] P.carrier}
    (h : ∀ x y, f (M.phi.frob x ⊗ₜ N.phi.frob y) = P.phi.frob (f (x ⊗ₜ y))) :
    f ∈ homs (tensor M N) P := fun x => by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => exact h x y

/-- The tensor product of two morphisms of `φ`-modules. -/
def tensorMap {M M' N N' : PhiBundle σ} (f : M ⟶ M') (g : N ⟶ N') : tensor M N ⟶ tensor M' N' :=
  ⟨TensorProduct.map (Hom.toLinearMap f) (Hom.toLinearMap g), mem_homs_tensor fun x y =>
    congrArg₂ (· ⊗ₜ[R] ·) (f.2 x) (g.2 y)⟩

instance : MonoidalCategoryStruct (PhiBundle σ) where
  tensorObj := tensor
  tensorUnit := unit σ
  tensorHom := tensorMap
  whiskerLeft M _ _ f := tensorMap (𝟙 M) f
  whiskerRight f N := tensorMap f (𝟙 N)
  associator M N P := isoOfLinearEquiv (TensorProduct.assoc R M.carrier N.carrier P.carrier)
    (mem_homs_tensor (M := tensor M N) (P := tensor M (tensor N P)) fun x z => by
      induction x using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul x y => rfl)
  leftUnitor M := isoOfLinearEquiv (TensorProduct.lid R M.carrier)
    (mem_homs_tensor (M := unit σ) fun a x => (M.phi.frob_smul a x).symm)
  rightUnitor M := isoOfLinearEquiv (TensorProduct.rid R M.carrier)
    (mem_homs_tensor (N := unit σ) fun x a => (M.phi.frob_smul a x).symm)

instance : MonoidalCategory (PhiBundle σ) :=
  Monoidal.induced (forget σ)
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      associator_eq := fun _ _ _ => ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      leftUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      rightUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

instance : (forget σ).Monoidal := Monoidal.fromInducedMonoidal _ _

/-- The symmetry `x ⊗ y ↦ y ⊗ x` of the tensor product of `φ`-modules. -/
def braiding (M N : PhiBundle σ) : tensor M N ≅ tensor N M :=
  isoOfLinearEquiv (TensorProduct.comm R M.carrier N.carrier)
    (mem_homs_tensor (P := tensor N M) fun _ _ => rfl)

instance : BraidedCategory (PhiBundle σ) :=
  .ofFaithful (forget σ) braiding fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : (forget σ).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : SymmetricCategory (PhiBundle σ) := .ofFaithful (forget σ)

end PhiBundle

end ComplementaryLemmas
