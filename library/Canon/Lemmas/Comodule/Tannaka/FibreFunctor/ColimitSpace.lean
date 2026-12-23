/-
The value of a functor at the regular comodule, as a colimit over finite-dimensional subcomodules.
-/
import Canon.Lemmas.Comodule.Tannaka.FunctorReconstruction
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Colimit.Module
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The colimit of a functor over the subcomodules of the regular comodule

For a linear functor `F` from finite-dimensional comodules over a coalgebra `A` to vector spaces,
`FDComod.RegularValue F` is the colimit of `F` at the finite-dimensional subcomodules of `A`. A
functional `ξ` on a comodule `M` gives `FDComod.coeffClass F M ξ : F M → RegularValue F`, the
image of the coefficient map of `ξ`; it is natural in `M` and linear in `ξ`.
-/

open scoped TensorProduct

open CategoryTheory

universe u v

noncomputable section

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

variable (k A) in
/-- The finite-dimensional subspaces of the coalgebra stable under the linear functionals. -/
abbrev StableSub : Type v :=
  {W : Submodule k A //
    Module.Finite k W ∧ ∀ φ : A →ₗ[k] k, ∀ w ∈ W, regAct φ w ∈ W}

instance (W : StableSub k A) : Module.Finite k W.1 := W.2.1

namespace StableSub

/-- The sum of two stable subspaces. -/
def sup (W V : StableSub k A) : StableSub k A :=
  ⟨W.1 ⊔ V.1, inferInstance, fun φ z hz => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    exact Submodule.add_mem_sup (W.2.2 φ x hx) (V.2.2 φ y hy)⟩

theorem le_sup_left (W V : StableSub k A) : W ≤ W.sup V :=
  show W.1 ≤ W.1 ⊔ V.1 from _root_.le_sup_left

theorem le_sup_right (W V : StableSub k A) : V ≤ W.sup V :=
  show V.1 ≤ W.1 ⊔ V.1 from _root_.le_sup_right

instance : IsDirectedOrder (StableSub k A) :=
  ⟨fun W V => ⟨W.sup V, le_sup_left W V, le_sup_right W V⟩⟩

instance : Nonempty (StableSub k A) :=
  ⟨⟨⊥, inferInstance, fun φ w hw => by simp [(Submodule.mem_bot k).1 hw]⟩⟩

/-- The comodule of a stable subspace. -/
abbrev comod (W : StableSub k A) : FDComod k A := regularSub W.1 W.2.2

/-- The counit on the comodule of a stable subspace. -/
def counitFun (W : StableSub k A) : W.comod →ₗ[k] k :=
  Coalgebra.counit ∘ₗ regularSubIncl W.1 W.2.2

theorem coeffMap_counitFun (W : StableSub k A) (x : W.comod) :
    coeffMap W.comod W.counitFun x = regularSubIncl W.1 W.2.2 x :=
  coeffMap_counit_comp _ _ x

/-- The stable subspace of the matrix coefficients of a functional on a comodule. -/
def ofCoeff (M : FDComod k A) (ξ : M →ₗ[k] k) : StableSub k A :=
  ⟨LinearMap.range (coeffMap M ξ), inferInstance, fun φ _ hw =>
    regAct_mem_range_coeffMap M ξ φ hw⟩

theorem ofCoeff_le {M : FDComod k A} {ξ : M →ₗ[k] k} {V : StableSub k A} :
    ofCoeff M ξ ≤ V ↔ ∀ v, coeffMap M ξ v ∈ V.1 :=
  ⟨fun h v => h ⟨v, rfl⟩, fun h _ ⟨v, hv⟩ => hv ▸ h v⟩

theorem ofCoeff_counitFun_le {W V : StableSub k A} (h : W ≤ V) :
    ofCoeff W.comod W.counitFun ≤ V :=
  ofCoeff_le.2 fun x => (coeffMap_counitFun W x).symm ▸ h (regularSubIncl_mem _ _ x)

/-- The map of comodules of a coefficient map into a stable subspace containing its values. -/
def coeffHom {M : FDComod k A} (ξ : M →ₗ[k] k) {V : StableSub k A} (h : ofCoeff M ξ ≤ V) :
    M ⟶ V.comod :=
  toRegularSub V.1 V.2.2 M ξ (ofCoeff_le.1 h)

theorem regularSubIncl_coeffHom {M : FDComod k A} (ξ : M →ₗ[k] k) {V : StableSub k A}
    (h : ofCoeff M ξ ≤ V) (v : M) :
    regularSubIncl V.1 V.2.2 (Hom.toLinearMap (coeffHom ξ h) v) = coeffMap M ξ v :=
  regularSubIncl_toRegularSub _ _ _ _ _ v

/-- A map into the comodule of a stable subspace is determined by the coefficient map of the
counit along it. -/
theorem eq_coeffHom {M : FDComod k A} {V : StableSub k A} (g : M ⟶ V.comod) (ξ : M →ₗ[k] k)
    (h : ofCoeff M ξ ≤ V) (hg : V.counitFun ∘ₗ Hom.toLinearMap g = ξ) : g = coeffHom ξ h :=
  hom_ext <| LinearMap.ext fun v => regularSubIncl_injective V.1 V.2.2 <| by
    rw [regularSubIncl_coeffHom, ← coeffMap_counitFun, coeffMap_hom, hg]

theorem counitFun_comp_coeffHom {M : FDComod k A} (ξ : M →ₗ[k] k) {V : StableSub k A}
    (h : ofCoeff M ξ ≤ V) : V.counitFun ∘ₗ Hom.toLinearMap (coeffHom ξ h) = ξ :=
  LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, counitFun, LinearMap.comp_apply, regularSubIncl_coeffHom,
      counit_coeffMap]

/-- The inclusion of stable subspaces as a map of comodules. -/
def inclusion (W V : StableSub k A) (h : W ≤ V) : W.comod ⟶ V.comod :=
  coeffHom W.counitFun (ofCoeff_counitFun_le h)

theorem inclusion_self (W : StableSub k A) : inclusion W W le_rfl = 𝟙 W.comod :=
  (eq_coeffHom (𝟙 W.comod) _ _ (LinearMap.comp_id _)).symm

theorem coeffHom_inclusion {M : FDComod k A} (ξ : M →ₗ[k] k) {W V : StableSub k A}
    (h : ofCoeff M ξ ≤ W) (hWV : W ≤ V) :
    coeffHom ξ h ≫ inclusion W V hWV = coeffHom ξ (h.trans hWV) :=
  eq_coeffHom _ _ _ <| by
    rw [toLinearMap_comp, ← LinearMap.comp_assoc, inclusion, counitFun_comp_coeffHom,
      counitFun_comp_coeffHom]

theorem inclusion_trans {W V U : StableSub k A} (h : W ≤ V) (h' : V ≤ U) :
    inclusion W V h ≫ inclusion V U h' = inclusion W U (h.trans h') :=
  coeffHom_inclusion _ _ h'

end StableSub

open StableSub

open scoped Classical in
variable (F : FDComod k A ⥤ ModuleCat.{u} k) in
/-- The value of `F` at the regular comodule: the colimit of `F` over the finite-dimensional
subcomodules of `A`. -/
def RegularValue : Type (max u v) :=
  Module.DirectLimit (fun W : StableSub k A => (F.obj W.comod : Type u))
    fun W V h => (F.map (inclusion W V h)).hom

variable (F : FDComod k A ⥤ ModuleCat.{u} k)

open scoped Classical

instance : DirectedSystem (fun W : StableSub k A => (F.obj W.comod : Type u))
    (fun W V h => (F.map (inclusion W V h)).hom) where
  map_self W x := by rw [inclusion_self, F.map_id]; rfl
  map_map U V W hUV hVW x := by
    rw [← inclusion_trans hUV hVW, F.map_comp]
    rfl

instance : AddCommGroup (RegularValue F) :=
  inferInstanceAs (AddCommGroup (Module.DirectLimit
    (fun W : StableSub k A => (F.obj W.comod : Type u))
    fun W V h => (F.map (inclusion W V h)).hom))

instance : Module k (RegularValue F) :=
  inferInstanceAs (Module k (Module.DirectLimit
    (fun W : StableSub k A => (F.obj W.comod : Type u))
    fun W V h => (F.map (inclusion W V h)).hom))

namespace RegularValue

/-- The canonical map from the value at a subcomodule to the value at the regular comodule. -/
def of (W : StableSub k A) : F.obj W.comod →ₗ[k] RegularValue F :=
  Module.DirectLimit.of k (StableSub k A) (fun W => (F.obj W.comod : Type u))
    (fun W V h => (F.map (inclusion W V h)).hom) W

variable {F}

/-- The canonical maps commute with the inclusions. -/
theorem of_map {W V : StableSub k A} (h : W ≤ V) (x : F.obj W.comod) :
    of F V ((F.map (inclusion W V h)).hom x) = of F W x :=
  Module.DirectLimit.of_f (f := fun W V h => (F.map (inclusion W V h)).hom) (hij := h)

/-- Every element comes from a subcomodule. -/
theorem exists_of (z : RegularValue F) : ∃ W x, of F W x = z :=
  Module.DirectLimit.exists_of z

/-- An element of a subcomodule that vanishes in the colimit vanishes at a larger one. -/
theorem zero_exact {W : StableSub k A} {x : F.obj W.comod} (h : of F W x = 0) :
    ∃ (V : StableSub k A) (hWV : W ≤ V), (F.map (inclusion W V hWV)).hom x = 0 :=
  Module.DirectLimit.of.zero_exact h

variable {P : Type*} [AddCommMonoid P] [Module k P]

/-- A compatible family of linear maps glues. -/
def lift (g : ∀ W : StableSub k A, F.obj W.comod →ₗ[k] P)
    (hg : ∀ W V h x, g V ((F.map (inclusion W V h)).hom x) = g W x) : RegularValue F →ₗ[k] P :=
  Module.DirectLimit.lift k (StableSub k A) (fun W => (F.obj W.comod : Type u))
    (fun W V h => (F.map (inclusion W V h)).hom) g hg

@[simp]
theorem lift_of (g : ∀ W : StableSub k A, F.obj W.comod →ₗ[k] P)
    (hg : ∀ W V h x, g V ((F.map (inclusion W V h)).hom x) = g W x) (W : StableSub k A)
    (x : F.obj W.comod) : lift g hg (of F W x) = g W x :=
  Module.DirectLimit.lift_of _ _ _

/-- Linear maps out of the colimit are determined on the subcomodules. -/
theorem hom_ext {g g' : RegularValue F →ₗ[k] P} (h : ∀ W x, g (of F W x) = g' (of F W x)) :
    g = g' :=
  LinearMap.ext fun z => by
    obtain ⟨W, x, rfl⟩ := exists_of z
    exact h W x

end RegularValue

/-- The class of a vector of `F M` under the coefficient map of a functional on `M`. -/
def coeffClass (M : FDComod k A) (ξ : M →ₗ[k] k) : F.obj M →ₗ[k] RegularValue F :=
  RegularValue.of F (ofCoeff M ξ) ∘ₗ (F.map (coeffHom ξ le_rfl)).hom

/-- A coefficient class computed in any stable subspace containing the coefficients. -/
theorem coeffClass_eq {M : FDComod k A} (ξ : M →ₗ[k] k) {V : StableSub k A}
    (h : ofCoeff M ξ ≤ V) (x : F.obj M) :
    coeffClass F M ξ x = RegularValue.of F V ((F.map (coeffHom ξ h)).hom x) := by
  rw [coeffClass, LinearMap.comp_apply,
    ← RegularValue.of_map h,
    ← coeffHom_inclusion ξ le_rfl h, F.map_comp]
  rfl

/-- Every value at a subcomodule is the class of the counit. -/
theorem of_eq_coeffClass (W : StableSub k A) (x : F.obj W.comod) :
    RegularValue.of F W x = coeffClass F W.comod W.counitFun x := by
  rw [coeffClass_eq F W.counitFun (ofCoeff_counitFun_le le_rfl),
    ← eq_coeffHom (𝟙 W.comod) _ _ (LinearMap.comp_id _), F.map_id]
  rfl

/-- Every element of the value at the regular comodule is a class. -/
theorem exists_eq_coeffClass (z : RegularValue F) :
    ∃ (W : StableSub k A) (x : F.obj W.comod), coeffClass F W.comod W.counitFun x = z := by
  obtain ⟨W, x, rfl⟩ := RegularValue.exists_of z
  exact ⟨W, x, (of_eq_coeffClass F W x).symm⟩

/-- The classes are natural in the comodule. -/
theorem coeffClass_map {M N : FDComod k A} (g : M ⟶ N) (ζ : N →ₗ[k] k) (x : F.obj M) :
    coeffClass F N ζ ((F.map g).hom x) = coeffClass F M (ζ ∘ₗ Hom.toLinearMap g) x := by
  have h : ofCoeff M (ζ ∘ₗ Hom.toLinearMap g) ≤ ofCoeff N ζ :=
    ofCoeff_le.2 fun v => ⟨_, coeffMap_hom g ζ v⟩
  have hg : g ≫ coeffHom ζ le_rfl = coeffHom (ζ ∘ₗ Hom.toLinearMap g) h :=
    eq_coeffHom _ _ _ <| by
      rw [toLinearMap_comp, ← LinearMap.comp_assoc, counitFun_comp_coeffHom]
  rw [coeffClass_eq F ζ le_rfl, coeffClass_eq F _ h, ← hg, F.map_comp]
  rfl

variable [F.Additive]

/-- The classes are additive in the functional. -/
theorem coeffClass_add (M : FDComod k A) (ξ ξ' : M →ₗ[k] k) (x : F.obj M) :
    coeffClass F M (ξ + ξ') x = coeffClass F M ξ x + coeffClass F M ξ' x := by
  let V := (ofCoeff M ξ).sup (ofCoeff M ξ')
  have h : ofCoeff M ξ ≤ V := StableSub.le_sup_left _ _
  have h' : ofCoeff M ξ' ≤ V := StableSub.le_sup_right _ _
  have hadd : ∀ v, coeffMap M (ξ + ξ') v = coeffMap M ξ v + coeffMap M ξ' v := fun v => by
    simp [coeffMap_apply, LinearMap.rTensor_add]
  have hs : ofCoeff M (ξ + ξ') ≤ V :=
    ofCoeff_le.2 fun v => hadd v ▸ V.1.add_mem (ofCoeff_le.1 h v) (ofCoeff_le.1 h' v)
  have heq : coeffHom ξ h + coeffHom ξ' h' = coeffHom (ξ + ξ') hs :=
    eq_coeffHom _ _ _ <| by
      rw [toLinearMap_add, LinearMap.comp_add, counitFun_comp_coeffHom, counitFun_comp_coeffHom]
  rw [coeffClass_eq F _ hs, coeffClass_eq F _ h, coeffClass_eq F _ h', ← heq, F.map_add,
    ModuleCat.hom_add, LinearMap.add_apply, map_add]

omit [F.Additive] in
/-- The classes are homogeneous in the functional. -/
theorem coeffClass_smul [F.Linear k] (M : FDComod k A) (c : k) (ξ : M →ₗ[k] k) (x : F.obj M) :
    coeffClass F M (c • ξ) x = c • coeffClass F M ξ x := by
  have hsmul : ∀ v, coeffMap M (c • ξ) v = c • coeffMap M ξ v := fun v => by
    simp [coeffMap_apply, LinearMap.rTensor_smul]
  have hs : ofCoeff M (c • ξ) ≤ ofCoeff M ξ :=
    ofCoeff_le.2 fun v => hsmul v ▸ Submodule.smul_mem _ c ⟨v, rfl⟩
  have heq : c • coeffHom ξ le_rfl = coeffHom (c • ξ) hs :=
    eq_coeffHom _ _ _ <| by
      rw [toLinearMap_smul, LinearMap.comp_smul, counitFun_comp_coeffHom]
  rw [coeffClass_eq F _ hs, coeffClass_eq F _ le_rfl, ← heq, Functor.map_smul,
    ModuleCat.hom_smul, LinearMap.smul_apply, map_smul]

end FDComod
