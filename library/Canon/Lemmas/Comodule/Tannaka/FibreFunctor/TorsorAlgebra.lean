/-
The algebra of a fibre functor at the regular comodule.
-/
import Canon.Lemmas.Comodule.Tannaka.FibreFunctor.ColimitSpace
import Canon.Lemmas.Comodule.Tannaka.Forgetful
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.RingTheory.FiniteType

/-!
# The algebra of the torsor of a fibre functor

For a linear monoidal functor `F` from finite-dimensional comodules over a bialgebra `A` to vector
spaces, the value of `F` at the regular comodule is an algebra: the product of the classes of
`(M, ξ, x)` and `(N, ζ, y)` is that of `(M ⊗ N, ξ ⊗ ζ, x ⊗ y)`. When `F` respects the exchange of
factors it is commutative; it is non-zero when `F` keeps monomorphisms, and finitely generated
when `A` is and `F` keeps epimorphisms. It is the algebra of functions on the torsor of
isomorphisms between `F` and the forgetful functor.
-/

open scoped TensorProduct Classical

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe u v

noncomputable section

namespace FDComod

open StableSub

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The tensor product of two functionals. -/
def tensorFun {M N : FDComod k A} (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) :
    (M ⊗ N : FDComod k A) →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ

theorem tensorFun_comp {M M' N N' : FDComod k A} (g : M ⟶ M') (h : N ⟶ N') (ξ : M' →ₗ[k] k)
    (ζ : N' →ₗ[k] k) :
    tensorFun ξ ζ ∘ₗ Hom.toLinearMap (g ⊗ₘ h) =
      tensorFun (ξ ∘ₗ Hom.toLinearMap g) (ζ ∘ₗ Hom.toLinearMap h) :=
  TensorProduct.ext' fun _ _ => rfl

theorem tensorFun_assoc {M N P : FDComod k A} (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) (θ : P →ₗ[k] k) :
    tensorFun ξ (tensorFun ζ θ) ∘ₗ Hom.toLinearMap (α_ M N P).hom =
      tensorFun (tensorFun ξ ζ) θ :=
  TensorProduct.ext_threefold fun x y z => (mul_assoc (ξ x) (ζ y) (θ z)).symm

theorem comp_leftUnitor {M : FDComod k A} (ξ : M →ₗ[k] k) :
    ξ ∘ₗ Hom.toLinearMap (λ_ M).hom =
      tensorFun (M := 𝟙_ (FDComod k A)) LinearMap.id ξ :=
  TensorProduct.ext' fun c m => map_smul ξ c m

theorem comp_rightUnitor {M : FDComod k A} (ξ : M →ₗ[k] k) :
    ξ ∘ₗ Hom.toLinearMap (ρ_ M).hom =
      tensorFun (N := 𝟙_ (FDComod k A)) ξ LinearMap.id :=
  TensorProduct.ext' fun m (c : k) =>
    (congrArg ξ (TensorProduct.rid_tmul (R := k) m c)).trans ((map_smul ξ c m).trans (mul_comm _ _))

variable (F : FDComod k A ⥤ ModuleCat.{u} k) [F.Monoidal] [F.Additive] [F.Linear k]

/-- The class of a product, as a bilinear map. -/
def prodClass (M N : FDComod k A) (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) :
    F.obj M →ₗ[k] F.obj N →ₗ[k] RegularValue F :=
  (TensorProduct.mk k (F.obj M) (F.obj N)).compr₂
    (coeffClass F (M ⊗ N) (tensorFun ξ ζ) ∘ₗ (μ F M N).hom)

omit [F.Additive] [F.Linear k] in
theorem prodClass_apply {M N : FDComod k A} (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) (x : F.obj M)
    (y : F.obj N) :
    prodClass F M N ξ ζ x y = coeffClass F (M ⊗ N) (tensorFun ξ ζ) ((μ F M N).hom (x ⊗ₜ y)) :=
  rfl

omit [F.Additive] [F.Linear k] in
theorem prodClass_map {M M' N N' : FDComod k A} (g : M ⟶ M') (h : N ⟶ N') (ξ : M' →ₗ[k] k)
    (ζ : N' →ₗ[k] k) (x : F.obj M) (y : F.obj N) :
    prodClass F M' N' ξ ζ ((F.map g).hom x) ((F.map h).hom y) =
      prodClass F M N (ξ ∘ₗ Hom.toLinearMap g) (ζ ∘ₗ Hom.toLinearMap h) x y := by
  have hμ : (μ F M' N').hom ((F.map g).hom x ⊗ₜ[k] (F.map h).hom y) =
      (F.map (g ⊗ₘ h)).hom ((μ F M N).hom (x ⊗ₜ[k] y)) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (μ_natural F g h)) (x ⊗ₜ[k] y)
  rw [prodClass_apply, prodClass_apply, hμ, coeffClass_map, tensorFun_comp]

/-- The product with a class, on the value at the regular comodule. -/
def mulClass (W : StableSub k A) : F.obj W.comod →ₗ[k] RegularValue F →ₗ[k] RegularValue F where
  toFun x := RegularValue.lift
    (fun V => prodClass F W.comod V.comod W.counitFun V.counitFun x) fun V V' h y => by
      have hc := prodClass_map F (𝟙 W.comod) (inclusion V V' h) W.counitFun V'.counitFun x y
      rw [F.map_id] at hc
      exact hc.trans (by rw [inclusion, counitFun_comp_coeffHom, toLinearMap_id, LinearMap.comp_id])
  map_add' x x' := RegularValue.hom_ext fun V y => by simp
  map_smul' c x := RegularValue.hom_ext fun V y => by simp

omit [F.Additive] [F.Linear k] in
theorem mulClass_of (W V : StableSub k A) (x : F.obj W.comod) (y : F.obj V.comod) :
    mulClass F W x (RegularValue.of F V y) =
      prodClass F W.comod V.comod W.counitFun V.counitFun x y := by
  simp only [mulClass, LinearMap.coe_mk, AddHom.coe_mk, RegularValue.lift_of]

/-- The product on the value at the regular comodule, bilinearly. -/
def mulValue : RegularValue F →ₗ[k] RegularValue F →ₗ[k] RegularValue F :=
  RegularValue.lift (mulClass F) fun W W' h x =>
    RegularValue.hom_ext fun V y => by
      have hc := prodClass_map F (inclusion W W' h) (𝟙 V.comod) W'.counitFun V.counitFun x y
      rw [F.map_id] at hc
      change mulClass F W' ((F.map (inclusion W W' h)).hom x) (RegularValue.of F V y) =
        mulClass F W x (RegularValue.of F V y)
      rw [mulClass_of, mulClass_of]
      exact hc.trans (by rw [inclusion, counitFun_comp_coeffHom, toLinearMap_id, LinearMap.comp_id])

omit [F.Additive] [F.Linear k] in
/-- The product of two classes. -/
theorem mulValue_coeffClass {M N : FDComod k A} (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) (x : F.obj M)
    (y : F.obj N) :
    mulValue F (coeffClass F M ξ x) (coeffClass F N ζ y) = prodClass F M N ξ ζ x y := by
  rw [coeffClass_eq F ξ le_rfl, coeffClass_eq F ζ le_rfl, mulValue,
    RegularValue.lift_of, mulClass_of, prodClass_map, counitFun_comp_coeffHom,
    counitFun_comp_coeffHom]

instance : Mul (RegularValue F) := ⟨fun a b => mulValue F a b⟩

instance : One (RegularValue F) :=
  ⟨coeffClass F (𝟙_ (FDComod k A)) LinearMap.id ((ε F).hom (1 : k))⟩

omit [F.Additive] [F.Linear k] in
theorem coeffClass_mul {M N : FDComod k A} (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) (x : F.obj M)
    (y : F.obj N) :
    coeffClass F M ξ x * coeffClass F N ζ y =
      coeffClass F (M ⊗ N) (tensorFun ξ ζ) ((μ F M N).hom (x ⊗ₜ y)) :=
  mulValue_coeffClass F ξ ζ x y

omit [F.Additive] [F.Linear k] in
theorem one_eq_coeffClass :
    (1 : RegularValue F) = coeffClass F (𝟙_ (FDComod k A)) LinearMap.id ((ε F).hom (1 : k)) :=
  rfl

omit [F.Additive] [F.Linear k] in
theorem regularValue_mul_assoc (a b c : RegularValue F) : a * b * c = a * (b * c) := by
  obtain ⟨W, x, rfl⟩ := exists_eq_coeffClass F a
  obtain ⟨V, y, rfl⟩ := exists_eq_coeffClass F b
  obtain ⟨U, z, rfl⟩ := exists_eq_coeffClass F c
  rw [coeffClass_mul, coeffClass_mul, coeffClass_mul, coeffClass_mul, ← tensorFun_assoc,
    ← coeffClass_map]
  exact congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (associativity F W.comod V.comod U.comod)) ((x ⊗ₜ[k] y) ⊗ₜ[k] z))

omit [F.Additive] [F.Linear k] in
theorem regularValue_one_mul (a : RegularValue F) : 1 * a = a := by
  obtain ⟨W, x, rfl⟩ := exists_eq_coeffClass F a
  rw [one_eq_coeffClass, coeffClass_mul, ← comp_leftUnitor, ← coeffClass_map]
  refine congrArg _ ?_
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (left_unitality F W.comod))
    ((1 : k) ⊗ₜ[k] x)
  exact h.symm.trans (one_smul k x)

omit [F.Additive] [F.Linear k] in
theorem regularValue_mul_one (a : RegularValue F) : a * 1 = a := by
  obtain ⟨W, x, rfl⟩ := exists_eq_coeffClass F a
  rw [one_eq_coeffClass, coeffClass_mul, ← comp_rightUnitor, ← coeffClass_map]
  refine congrArg _ ?_
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (right_unitality F W.comod))
    (x ⊗ₜ[k] (1 : k))
  exact h.symm.trans (one_smul k x)

instance : Ring (RegularValue F) :=
  { (inferInstance : AddCommGroup (RegularValue F)), (inferInstance : Mul (RegularValue F)),
    (inferInstance : One (RegularValue F)) with
    mul_assoc := regularValue_mul_assoc F
    one_mul := regularValue_one_mul F
    mul_one := regularValue_mul_one F
    zero_mul := fun a => LinearMap.map_zero₂ (mulValue F) a
    mul_zero := fun a => map_zero (mulValue F a)
    left_distrib := fun a => map_add (mulValue F a)
    right_distrib := fun a b c => LinearMap.map_add₂ (mulValue F) a b c }

instance : Algebra k (RegularValue F) :=
  Algebra.ofModule (fun c a b => LinearMap.map_smul₂ (mulValue F) c a b)
    fun c a b => map_smul (mulValue F a) c b

omit [F.Additive] [F.Linear k] in
/-- The class of the unit is not zero when the functor keeps monomorphisms. -/
theorem nontrivial_regularValue [F.PreservesMonomorphisms] : Nontrivial (RegularValue F) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  rw [one_eq_coeffClass] at h
  have h := (coeffClass_eq F (M := 𝟙_ (FDComod k A)) LinearMap.id le_rfl _).symm.trans h
  obtain ⟨V, hWV, hz⟩ := RegularValue.zero_exact h
  have hinj : Function.Injective (Hom.toLinearMap
      (coeffHom (M := 𝟙_ (FDComod k A)) LinearMap.id le_rfl ≫ inclusion _ V hWV)) := by
    intro c d hcd
    have h1 := congrArg (fun v => Coalgebra.counit (R := k) (regularSubIncl V.1 V.2.2 v)) hcd
    simpa only [coeffHom_inclusion, regularSubIncl_coeffHom, counit_coeffMap,
      LinearMap.id_apply] using h1
  have : Mono (coeffHom (M := 𝟙_ (FDComod k A)) LinearMap.id le_rfl ≫ inclusion _ V hWV) :=
    mono_of_injective hinj
  have hFinj := (ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (F.map
    (coeffHom (M := 𝟙_ (FDComod k A)) LinearMap.id le_rfl ≫ inclusion _ V hWV)))
  have hε : (ε F).hom (1 : k) = 0 := hFinj <| by
    rw [F.map_comp, map_zero]
    exact hz
  have h1 := (ModuleCat.mono_iff_injective (ε F)).1 inferInstance
    (hε.trans (map_zero (ε F).hom).symm)
  exact one_ne_zero h1

end FDComod
