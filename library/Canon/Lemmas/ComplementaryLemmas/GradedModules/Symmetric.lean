import Canon.Lemmas.ComplementaryLemmas.GradedModules.Monoidal
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetry of graded modules

Graded modules form a symmetric monoidal category. The symmetry has the sign of Koszul: it changes
the sign when it exchanges two elements of odd degree.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.GradedModules

/-- The sign `(-1)ⁿ` in a ring. -/
def sign (R : Type*) [Ring R] (n : ℤ) : R := ((n.negOnePow : ℤ) : R)

/-- The sign of a sum is the product of the signs. -/
theorem sign_add (R : Type*) [Ring R] (m n : ℤ) : sign R (m + n) = sign R m * sign R n := by
  rw [sign, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
  rfl

/-- The sign of zero is one. -/
theorem sign_zero (R : Type*) [Ring R] : sign R 0 = 1 := by
  rw [sign, Int.negOnePow_zero, Units.val_one, Int.cast_one]

/-- The square of a sign is one. -/
theorem sign_mul_self (R : Type*) [Ring R] (n : ℤ) : sign R n * sign R n = 1 := by
  rw [sign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The sign acts on a module as the unit `(-1)ⁿ` of the integers does. -/
theorem sign_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (n : ℤ) (x : M) :
    sign R n • x = n.negOnePow • x := by
  rw [sign, Int.cast_smul_eq_zsmul, Units.smul_def]

namespace GradedMod

variable {R : Type u} [CommRing R] (X Y : GradedMod R)

/-- The linear map that exchanges the factors of a tensor product of graded modules, with the sign
`(-1)ⁱʲ` on elements of degrees `i` and `j`. -/
def signFlip : X.carrier ⊗[R] Y.carrier →ₗ[R] Y.carrier ⊗[R] X.carrier :=
  TensorProduct.lift (X.desc fun i => LinearMap.flip (Y.desc fun j => sign R (i * j) •
    (TensorProduct.mk R Y.carrier X.carrier).compl₁₂ (Y.piece j).subtype (X.piece i).subtype))

variable {X Y}

/-- The value of `signFlip` on the tensor of two homogeneous elements. -/
theorem signFlip_tmul {i j : ℤ} {v : X.carrier} (hv : v ∈ X.piece i) {w : Y.carrier}
    (hw : w ∈ Y.piece j) : signFlip X Y (v ⊗ₜ w) = sign R (i * j) • w ⊗ₜ[R] v := by
  rw [signFlip, TensorProduct.lift.tmul, desc_of_mem _ hv, LinearMap.flip_apply, desc_of_mem _ hw]
  rfl

/-- The map `signFlip` is its own inverse. -/
theorem signFlip_signFlip : signFlip Y X ∘ₗ signFlip X Y = LinearMap.id :=
  tensor_ext fun i j v hv w hw => by
    rw [LinearMap.comp_apply, signFlip_tmul hv hw, map_smul, signFlip_tmul hw hv, smul_smul,
      mul_comm j i, sign_mul_self, one_smul, LinearMap.id_apply]

/-- The map `signFlip` preserves the degree. -/
theorem signFlip_mem {n : ℤ} {t : X.carrier ⊗[R] Y.carrier} (ht : t ∈ tensorPiece X Y n) :
    signFlip X Y t ∈ tensorPiece Y X n := by
  refine apply_mem_of_tmul (signFlip X Y) (fun i j hij v hv w hw => ?_) ht
  rw [signFlip_tmul hv hw]
  exact Submodule.smul_mem _ _ (tmul_mem ((add_comm j i).trans hij) hw hv)

variable (X Y) in
/-- The symmetry of graded modules, with the sign of Koszul. -/
def braiding : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (LinearEquiv.ofLinearMap (signFlip X Y) (signFlip Y X) signFlip_signFlip
    signFlip_signFlip).toModuleIso (fun _ _ => signFlip_mem) (fun _ _ => signFlip_mem)

instance : BraidedCategory (GradedMod R) where
  braiding := braiding
  braiding_naturality_right X Y Z f := by
    refine hom_ext (ModuleCat.hom_ext (tensor_ext fun i j v hv w hw => ?_))
    change signFlip X Z (v ⊗ₜ f.toHom w) = f.toHom.hom.rTensor X.carrier (signFlip X Y (v ⊗ₜ w))
    rw [signFlip_tmul hv hw, signFlip_tmul hv (f.mem j w hw), map_smul, LinearMap.rTensor_tmul]
  braiding_naturality_left {X Y} f Z := by
    refine hom_ext (ModuleCat.hom_ext (tensor_ext fun i j v hv w hw => ?_))
    change signFlip Y Z (f.toHom v ⊗ₜ w) = f.toHom.hom.lTensor Z.carrier (signFlip X Z (v ⊗ₜ w))
    rw [signFlip_tmul hv hw, signFlip_tmul (f.mem i v hv) hw, map_smul, LinearMap.lTensor_tmul]
  hexagon_forward X Y Z := by
    refine hom_ext (ModuleCat.hom_ext (TensorProduct.ext (tensor_ext fun i j v hv w hw =>
      linearMap_ext fun k u hu => ?_)))
    change TensorProduct.assoc R _ _ _ (signFlip X (Y ⊗ Z) (v ⊗ₜ (w ⊗ₜ u))) =
      (signFlip X Z).lTensor Y.carrier (TensorProduct.assoc R _ _ _ (signFlip X Y (v ⊗ₜ w) ⊗ₜ u))
    refine (congrArg (TensorProduct.assoc R Y.carrier Z.carrier X.carrier)
      (signFlip_tmul (Y := Y ⊗ Z) hv (tmul_mem rfl hw hu))).trans ?_
    refine (map_smul (TensorProduct.assoc R Y.carrier Z.carrier X.carrier) _ _).trans ?_
    change sign R (i * (j + k)) • w ⊗ₜ[R] (u ⊗ₜ[R] v) = _
    rw [signFlip_tmul hv hw, ← TensorProduct.smul_tmul', map_smul, map_smul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, signFlip_tmul hv hu,
      TensorProduct.tmul_smul, smul_smul, ← sign_add, ← mul_add]
  hexagon_reverse X Y Z := by
    rw [← cancel_epi (α_ X Y Z).hom, Iso.hom_inv_id_assoc]
    refine hom_ext (ModuleCat.hom_ext (TensorProduct.ext (tensor_ext fun i j v hv w hw =>
      linearMap_ext fun k u hu => ?_)))
    change (TensorProduct.assoc R _ _ _).symm (signFlip (X ⊗ Y) Z ((v ⊗ₜ w) ⊗ₜ u)) =
      (signFlip X Z).rTensor Y.carrier
        ((TensorProduct.assoc R _ _ _).symm (v ⊗ₜ signFlip Y Z (w ⊗ₜ u)))
    refine (congrArg (TensorProduct.assoc R Z.carrier X.carrier Y.carrier).symm
      (signFlip_tmul (X := X ⊗ Y) (tmul_mem rfl hv hw) hu)).trans ?_
    refine (map_smul (TensorProduct.assoc R Z.carrier X.carrier Y.carrier).symm _ _).trans ?_
    change sign R ((i + j) * k) • (u ⊗ₜ[R] v) ⊗ₜ[R] w = _
    rw [signFlip_tmul hw hu, TensorProduct.tmul_smul, map_smul, map_smul,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, signFlip_tmul hv hu,
      ← TensorProduct.smul_tmul', smul_smul, ← sign_add, ← add_mul, add_comm j i]

instance : SymmetricCategory (GradedMod R) where
  symmetry _ _ := hom_ext (ModuleCat.hom_ext signFlip_signFlip)

/-- The symmetry on the tensor of two homogeneous elements. -/
theorem braiding_tmul {i j : ℤ} {v : X.carrier} (hv : v ∈ X.piece i) {w : Y.carrier}
    (hw : w ∈ Y.piece j) :
    (β_ X Y).hom.toHom (v ⊗ₜ[R] w) = (i * j).negOnePow • w ⊗ₜ[R] v :=
  (signFlip_tmul hv hw).trans (sign_smul _ _)

end GradedMod

end ComplementaryLemmas.GradedModules

end
