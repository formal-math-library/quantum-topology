/-
Natural endomorphisms of the underlying space of a finite-dimensional comodule.
-/
import Canon.Lemmas.Comodule.Tannaka.RegularSubcomodule
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Natural endomorphisms of the underlying space of a comodule

Let `A` be a coalgebra over a field `k`. Every family of linear endomorphisms of the
finite-dimensional right comodules that commutes with the maps of comodules is the action of one
linear functional on `A`, and the functional is unique. A natural endomorphism of the identity
functor is the action of a functional that commutes with all functionals under convolution.

* `FDComod.act_injective`: a functional is determined by its actions.
* `FDComod.exists_act_eq`: a natural family of endomorphisms is an action.
* `FDComod.act_mem_homSubmodule_iff_commute`: a functional acts by maps of comodules exactly
  when it is central for the convolution.
* `FDComod.exists_act_eq_of_natTrans`: endomorphisms of the identity functor are actions of
  central functionals.
-/

open scoped TensorProduct

open CategoryTheory WithConv

universe u v

noncomputable section

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- A functional is determined by its actions on the finite-dimensional comodules. -/
theorem act_injective {φ ψ : A →ₗ[k] k} (h : ∀ M : FDComod k A, act φ M = act ψ M) : φ = ψ := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, hx⟩ := exists_regularSubIncl_eq (orbitSpan a)
    (fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw) (self_mem_orbitSpan a)
  rw [← hx, ← counit_regAct φ, ← counit_regAct ψ, ← regularSubIncl_act, ← regularSubIncl_act, h]

/-- The image of a coefficient map is stable under the linear functionals. -/
theorem regAct_mem_range_coeffMap (M : FDComod k A) (ξ : M →ₗ[k] k) (φ : A →ₗ[k] k) {w : A}
    (hw : w ∈ LinearMap.range (coeffMap M ξ)) : regAct φ w ∈ LinearMap.range (coeffMap M ξ) := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨act φ M v, coeffMap_act M ξ φ v⟩

/-- Two vectors of comodules with the same matrix coefficient have the same matrix coefficient
after any natural family of endomorphisms. -/
theorem apply_eq_of_coeffMap_eq (η : ∀ M : FDComod k A, M →ₗ[k] M)
    (hη : ∀ {M N : FDComod k A} (f : M ⟶ N),
      Hom.toLinearMap f ∘ₗ η M = η N ∘ₗ Hom.toLinearMap f)
    {M N : FDComod k A} (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) (v : M) (w : N)
    (h : coeffMap M ξ v = coeffMap N ζ w) : ξ (η M v) = ζ (η N w) := by
  let W := LinearMap.range (coeffMap M ξ) ⊔ LinearMap.range (coeffMap N ζ)
  have hW : ∀ φ : A →ₗ[k] k, ∀ z ∈ W, regAct φ z ∈ W := by
    intro φ z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    exact Submodule.add_mem_sup (regAct_mem_range_coeffMap M ξ φ hx)
      (regAct_mem_range_coeffMap N ζ φ hy)
  let f := toRegularSub W hW M ξ fun v => Submodule.mem_sup_left ⟨v, rfl⟩
  let g := toRegularSub W hW N ζ fun w => Submodule.mem_sup_right ⟨w, rfl⟩
  have hfg : Hom.toLinearMap f v = Hom.toLinearMap g w :=
    regularSubIncl_injective W hW
      (((regularSubIncl_toRegularSub W hW M ξ _ v).trans h).trans
        (regularSubIncl_toRegularSub W hW N ζ _ w).symm)
  calc ξ (η M v) = Coalgebra.counit (R := k) (coeffMap M ξ (η M v)) :=
        (counit_coeffMap M ξ _).symm
    _ = Coalgebra.counit (R := k) (regularSubIncl W hW (η _ (Hom.toLinearMap f v))) := by
        rw [← LinearMap.comp_apply (η _), ← hη f, LinearMap.comp_apply,
          regularSubIncl_toRegularSub]
    _ = Coalgebra.counit (R := k) (coeffMap N ζ (η N w)) := by
        rw [hfg, ← LinearMap.comp_apply (η _), ← hη g, LinearMap.comp_apply,
          regularSubIncl_toRegularSub]
    _ = ζ (η N w) := counit_coeffMap N ζ _

/-- A natural family of endomorphisms of the underlying spaces of the finite-dimensional
comodules is the action of a linear functional. -/
theorem exists_act_eq (η : ∀ M : FDComod k A, M →ₗ[k] M)
    (hη : ∀ {M N : FDComod k A} (f : M ⟶ N),
      Hom.toLinearMap f ∘ₗ η M = η N ∘ₗ Hom.toLinearMap f) :
    ∃ φ : A →ₗ[k] k, ∀ M, η M = act φ M := by
  classical
  have hst : ∀ (a : A), ∀ φ : A →ₗ[k] k, ∀ w ∈ orbitSpan (k := k) a,
      regAct φ w ∈ orbitSpan (k := k) a := fun a φ w hw => regAct_mem_orbitSpan a φ hw
  let S : A → FDComod k A := fun a => regularSub (orbitSpan a) (hst a)
  let ε : ∀ a, S a →ₗ[k] k := fun a => Coalgebra.counit ∘ₗ regularSubIncl _ (hst a)
  have hex : ∀ a, ∃ x : S a, regularSubIncl _ (hst a) x = a :=
    fun a => exists_regularSubIncl_eq _ _ (self_mem_orbitSpan a)
  choose x hx using hex
  let val : A → k := fun a => ε a (η (S a) (x a))
  have key : ∀ (M : FDComod k A) (ξ : M →ₗ[k] k) (v : M), ξ (η M v) = val (coeffMap M ξ v) := by
    intro M ξ v
    refine apply_eq_of_coeffMap_eq η hη ξ (ε _) v (x _) ?_
    rw [coeffMap_counit_comp, hx]
  have hlin : ∀ (c : k) (a b : A), val (c • a + b) = c * val a + val b := by
    intro c a b
    let W := orbitSpan (k := k) a ⊔ orbitSpan (k := k) b
    have hW : ∀ φ : A →ₗ[k] k, ∀ z ∈ W, regAct φ z ∈ W := by
      intro φ z hz
      obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 hz
      rw [map_add]
      exact Submodule.add_mem_sup (hst a φ y hy) (hst b φ y' hy')
    have hval : ∀ y, val (regularSubIncl W hW y) =
        (Coalgebra.counit ∘ₗ regularSubIncl W hW) (η (regularSub W hW) y) := by
      intro y
      rw [key, coeffMap_counit_comp]
    obtain ⟨y, hy⟩ := exists_regularSubIncl_eq W hW
      (Submodule.mem_sup_left (self_mem_orbitSpan a))
    obtain ⟨z, hz⟩ := exists_regularSubIncl_eq W hW
      (Submodule.mem_sup_right (self_mem_orbitSpan b))
    have hc : regularSubIncl W hW (c • y + z) = c • a + b := by rw [map_add, map_smul, hy, hz]
    have h1 := hval (c • y + z)
    have h2 := hval y
    have h3 := hval z
    rw [hc, map_add, map_smul, map_add, map_smul, smul_eq_mul, ← h2, ← h3] at h1
    rwa [hy, hz] at h1
  have h0 : val 0 = 0 := by simpa using hlin 1 0 0
  let φ : A →ₗ[k] k :=
    { toFun := val
      map_add' := fun a b => by simpa using hlin 1 a b
      map_smul' := fun c a => by simpa [h0] using hlin c a 0 }
  refine ⟨φ, fun M => LinearMap.ext fun v => ?_⟩
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ => ?_)
  rw [map_sub, apply_act, key]
  exact sub_self _

/-- The convolution of functionals, in the notation of the action. -/
theorem ofConv_mul (φ ψ : WithConv (A →ₗ[k] k)) :
    (φ * ψ).ofConv =
      LinearMap.mul' k k ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv ∘ₗ Coalgebra.comul :=
  rfl

/-- The action turns convolution into composition. -/
theorem act_mul (φ ψ : WithConv (A →ₗ[k] k)) (M : FDComod k A) :
    act (φ * ψ).ofConv M = act φ.ofConv M ∘ₗ act ψ.ofConv M := by
  rw [ofConv_mul, act_comp_act]

/-- A functional acts by maps of comodules exactly when it commutes with all functionals under
convolution. -/
theorem act_mem_homSubmodule_iff_commute (φ : A →ₗ[k] k) :
    (∀ M : FDComod k A, act φ M ∈ homSubmodule M M) ↔
      ∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv φ) ψ := by
  constructor
  · intro h ψ
    refine WithConv.ofConv_injective (act_injective fun M => ?_)
    rw [act_mul, act_mul]
    exact act_comm ψ.ofConv (ofHom (act φ M) (h M))
  · intro h M
    refine mem_homSubmodule_of_forall_act_comm _ fun ψ => ?_
    have h1 := congrArg (fun x => act (ofConv x) M) (h (toConv ψ)).eq
    simpa only [act_mul, ofConv_toConv] using h1

/-- An endomorphism of the identity functor on finite-dimensional comodules is the action of a
functional, which is central for the convolution. -/
theorem exists_act_eq_of_natTrans (η : 𝟭 (FDComod k A) ⟶ 𝟭 (FDComod k A)) :
    ∃ φ : A →ₗ[k] k, (∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv φ) ψ) ∧
      ∀ M, Hom.toLinearMap (η.app M) = act φ M := by
  obtain ⟨φ, hφ⟩ := exists_act_eq (fun M => Hom.toLinearMap (η.app M)) fun {_ _} f => by
    exact (congrArg Hom.toLinearMap (η.naturality f)).symm
  refine ⟨φ, (act_mem_homSubmodule_iff_commute φ).1 fun M => ?_, hφ⟩
  rw [← hφ M]
  exact (η.app M).2

/-- The endomorphism of the identity functor given by a central functional. -/
def centralAct (φ : A →ₗ[k] k) (hφ : ∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv φ) ψ) :
    𝟭 (FDComod k A) ⟶ 𝟭 (FDComod k A) where
  app M := ofHom (act φ M) ((act_mem_homSubmodule_iff_commute φ).2 hφ M)
  naturality _ _ f := hom_ext (act_comm φ f).symm

@[simp]
theorem toLinearMap_centralAct_app (φ : A →ₗ[k] k)
    (hφ : ∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv φ) ψ) (M : FDComod k A) :
    Hom.toLinearMap ((centralAct φ hφ).app M) = act φ M :=
  rfl

end FDComod
