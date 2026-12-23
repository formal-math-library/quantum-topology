/-
The two categories of weight modules of the unrolled quantum group of `sl(2)` are isomorphic.
-/
import Canon.QuantumGroup.UnrolledTensor
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule

/-!
# Weight modules of the unrolled quantum group in the two parts of the library

`QuantumGroup.UnrolledSl2.WeightModuleB r` consists of representations of the unrolled quantum
group on which `E ^ r` and `F ^ r` vanish; `Canon.UnrolledWeightModule r` consists of modules over
the quotient algebra in which these powers are zero.  The restriction of the action along the
quotient map is an isomorphism of categories between the two.

## Main definitions

* `CGP.Bridge.restrictedMap r`: the quotient map of algebras.
* `CGP.Bridge.toOtherModule r`: the functor to modules over the quotient.
* `CGP.Bridge.moduleEquiv r`: the bijection of objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2

namespace CGP.Bridge

variable {r : ℕ}

/-- The scalar `q` squared is `q ^ 2`. -/
theorem rootQ_sq : ((rootQ r : ℂˣ) : ℂ) ^ 2 = Canon.qPow r 2 := by
  show Complex.exp _ ^ 2 = Complex.exp _
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The inverse square of `q` is `q ^ (-2)`. -/
theorem rootQ_inv_sq : ((rootQ r : ℂˣ) : ℂ)⁻¹ ^ 2 = Canon.qPow r (-2) := by
  rw [inv_pow, rootQ_sq, Canon.qPow_neg]

/-- The difference `q - q⁻¹` is `{1}`. -/
theorem rootQ_sub_inv :
    ((rootQ r : ℂˣ) : ℂ) - ((rootQ r : ℂˣ) : ℂ)⁻¹ = Canon.qBracket r 1 := by
  rw [Canon.qBracket, Canon.qPow_neg]
  rfl

variable (r) in
/-- The quotient map from the unrolled quantum group to its quotient by `E ^ r` and `F ^ r`. -/
def restrictedMap : UnrolledSl2 ℂ (rootQ r) →ₐ[ℂ] (Canon.UnrolledQuantumGroup.Carrier r) :=
  open Canon.UnrolledQuantumGroup in
  UnrolledSl2.lift E F K Kinv H (eq_of_rel .H_mul_K) (eq_of_rel .H_mul_Kinv) (eq_of_rel .H_E)
    ((eq_of_rel .H_F).trans (neg_smul _ _).symm) (eq_of_rel .K_mul_Kinv) (eq_of_rel .Kinv_mul_K)
    (by rw [rootQ_sq]; exact eq_of_rel .K_E) (by rw [rootQ_inv_sq]; exact eq_of_rel .K_F)
    (by rw [rootQ_sub_inv]; exact eq_of_rel .E_F)

@[simp] theorem restrictedMap_E :
    restrictedMap r UnrolledSl2.E = Canon.UnrolledQuantumGroup.E := lift_E ..

@[simp] theorem restrictedMap_F :
    restrictedMap r UnrolledSl2.F = Canon.UnrolledQuantumGroup.F := lift_F ..

@[simp] theorem restrictedMap_H :
    restrictedMap r UnrolledSl2.H = Canon.UnrolledQuantumGroup.H := lift_H ..

@[simp] theorem restrictedMap_K :
    restrictedMap r UnrolledSl2.K = Canon.UnrolledQuantumGroup.K := lift_K ..

@[simp] theorem restrictedMap_Kinv :
    restrictedMap r UnrolledSl2.Kinv = Canon.UnrolledQuantumGroup.Kinv := lift_Kinv ..

/-- The action of a weight module, as an action of the quotient algebra. -/
def restrictedAction (X : WeightModuleB r) : Canon.UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End
    ℂ X.obj.V :=
  Canon.UnrolledQuantumGroup.lift (X.obj.ρ UnrolledSl2.E) (X.obj.ρ UnrolledSl2.F)
    (X.obj.ρ UnrolledSl2.H) (X.obj.ρ UnrolledSl2.K) (X.obj.ρ UnrolledSl2.Kinv) fun a b h => by
    cases h
    case K_mul_Kinv => rw [← map_mul, UnrolledSl2.K_mul_Kinv, map_one]
    case Kinv_mul_K => rw [← map_mul, UnrolledSl2.Kinv_mul_K, map_one]
    case H_mul_K => rw [← map_mul, UnrolledSl2.H_mul_K, map_mul]
    case H_mul_Kinv => rw [← map_mul, UnrolledSl2.H_mul_Kinv, map_mul]
    case H_E => rw [← map_mul, ← map_mul, ← map_sub, H_mul_E_sub, map_smul]
    case H_F => rw [← map_mul, ← map_mul, ← map_sub, H_mul_F_sub, map_smul, neg_smul]
    case K_E => rw [← map_mul, ← map_mul, K_mul_E_mul_Kinv, map_smul, rootQ_sq]
    case K_F => rw [← map_mul, ← map_mul, K_mul_F_mul_Kinv, map_smul, rootQ_inv_sq]
    case E_F => rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_smul, map_sub, rootQ_sub_inv]
    case E_pow => exact X.E_pow
    case F_pow => exact X.F_pow

/-- The restricted action extends the action. -/
theorem restrictedAction_comp (X : WeightModuleB r) :
    (restrictedAction X).comp (restrictedMap r) = X.obj.ρ := by
  apply UnrolledSl2.hom_ext <;> simp [restrictedAction]

/-- The restricted action at the image of an element is the action of the element. -/
theorem restrictedAction_restrictedMap (X : WeightModuleB r) (a : UnrolledSl2 ℂ (rootQ r)) :
    restrictedAction X (restrictedMap r a) = X.obj.ρ a :=
  DFunLike.congr_fun (restrictedAction_comp X) a

/-- The quotient map is surjective. -/
theorem restrictedMap_surjective : Function.Surjective (restrictedMap r) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← Canon.UnrolledQuantumGroup.adjoin_generators,
    Algebra.adjoin_le_iff]
  rintro a (rfl | rfl | rfl | rfl | rfl)
  exacts [⟨_, restrictedMap_E⟩, ⟨_, restrictedMap_F⟩, ⟨_, restrictedMap_H⟩, ⟨_, restrictedMap_K⟩,
    ⟨_, restrictedMap_Kinv⟩]

variable [r.AtLeastTwo]

/-- The module over the quotient algebra of a weight module. -/
def toOtherObj (X : WeightModuleB r) : Canon.UnrolledWeightModule r :=
  ⟨⟨FGModuleCat.of ℂ X.obj.V, restrictedAction X⟩, by
    refine ⟨?_, fun μ x hx => ?_⟩
    · show ⨆ μ, Module.End.eigenspace (restrictedAction X Canon.UnrolledQuantumGroup.H) μ = ⊤
      rw [← restrictedMap_H, restrictedAction_restrictedMap]
      exact X.iSup_eigenspace
    · have hx' := Module.End.mem_eigenspace_iff.1 hx
      show restrictedAction X Canon.UnrolledQuantumGroup.K x = _
      have hH : X.obj.ρ UnrolledSl2.H x = μ • x := by
        rw [← restrictedAction_restrictedMap X UnrolledSl2.H, restrictedMap_H]
        exact hx'
      rw [← restrictedMap_K, restrictedAction_restrictedMap]
      exact X.K_apply hH⟩

/-- The weight module of a module over the quotient algebra. -/
def ofOtherObj (Y : Canon.UnrolledWeightModule r) : WeightModuleB r :=
  ⟨⟨↥Y.obj.toFGModuleCat, Y.obj.action.comp (restrictedMap r)⟩, by
    refine ⟨?_, fun μ x hx => ?_, ?_, ?_⟩
    · show ⨆ μ, Module.End.eigenspace (Y.obj.action (restrictedMap r UnrolledSl2.H)) μ = ⊤
      rw [restrictedMap_H]
      exact Y.property.1
    · show Y.obj.action (restrictedMap r UnrolledSl2.K) x = _
      rw [restrictedMap_K]
      refine Y.property.2 μ x (Module.End.mem_eigenspace_iff.2 ?_)
      have hx' : Y.obj.action (restrictedMap r UnrolledSl2.H) x = μ • x := hx
      rwa [restrictedMap_H] at hx'
    · show Y.obj.action (restrictedMap r UnrolledSl2.E) ^ r = 0
      rw [restrictedMap_E, ← map_pow, Canon.UnrolledQuantumGroup.E_pow, map_zero]
    · show Y.obj.action (restrictedMap r UnrolledSl2.F) ^ r = 0
      rw [restrictedMap_F, ← map_pow, Canon.UnrolledQuantumGroup.F_pow, map_zero]⟩

/-- Reading a weight module over the quotient algebra and back gives the module. -/
theorem ofOtherObj_toOtherObj (X : WeightModuleB r) : ofOtherObj (toOtherObj X) = X := by
  obtain ⟨⟨V, ρ⟩, hX⟩ := X
  refine ObjectProperty.FullSubcategory.ext ?_
  exact congrArg (fun σ => Hopf.FDRep.mk (k := ℂ) V σ) (restrictedAction_comp _)

/-- Reading a module over the quotient algebra as a weight module and back gives the module. -/
theorem toOtherObj_ofOtherObj (Y : Canon.UnrolledWeightModule r) :
    toOtherObj (ofOtherObj Y) = Y := by
  obtain ⟨⟨M, σ⟩, hY⟩ := Y
  refine ObjectProperty.FullSubcategory.ext ?_
  refine congrArg (fun σ => Canon.FinDimModule.mk M σ)
    (AlgHom.ext fun a => ?_)
  obtain ⟨b, rfl⟩ := restrictedMap_surjective a
  exact restrictedAction_restrictedMap _ b

variable (r) in
/-- The weight modules of the two parts of the library correspond bijectively. -/
def moduleEquiv : WeightModuleB r ≃ Canon.UnrolledWeightModule r where
  toFun := toOtherObj
  invFun := ofOtherObj
  left_inv := ofOtherObj_toOtherObj
  right_inv := toOtherObj_ofOtherObj

omit [r.AtLeastTwo] in
/-- A homomorphism of weight modules commutes with the restricted actions. -/
theorem restrictedAction_comm {X Y : WeightModuleB r} (f : X ⟶ Y)
    (a : Canon.UnrolledQuantumGroup.Carrier r) :
    f.hom.1 ∘ₗ restrictedAction X a = restrictedAction Y a ∘ₗ f.hom.1 := by
  obtain ⟨b, rfl⟩ := restrictedMap_surjective a
  rw [restrictedAction_restrictedMap, restrictedAction_restrictedMap]
  exact f.hom.2 b

variable (r) in
/-- The functor from weight modules to the weight modules over the quotient algebra. -/
def toOtherModule : WeightModuleB r ⥤ Canon.UnrolledWeightModule r where
  obj := toOtherObj
  map f := ObjectProperty.homMk ⟨FGModuleCat.ofHom f.hom.1, restrictedAction_comm f⟩

instance : (toOtherModule r).Faithful where
  map_injective {X Y} f g h := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    exact congrArg (fun φ => φ.hom.hom.hom.hom) h

instance : (toOtherModule r).Full where
  map_surjective {X Y} g := ⟨ObjectProperty.homMk ⟨g.hom.hom.hom.hom, fun b => by
    rw [← restrictedAction_restrictedMap X b, ← restrictedAction_restrictedMap Y b]
    exact g.hom.comm _⟩, rfl⟩

instance : (toOtherModule r).Additive where
  map_add := rfl

instance : (toOtherModule r).Linear ℂ where
  map_smul _ _ := rfl

end CGP.Bridge
