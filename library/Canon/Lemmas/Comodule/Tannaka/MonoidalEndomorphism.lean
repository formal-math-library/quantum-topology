/-
Monoidal endomorphisms of the underlying space and of the identity functor of comodules.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Tannaka.NaturalEndomorphism
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# Points and central points from monoidal endomorphisms

Let `A` be a bialgebra over a field `k`, seen as the functions on an affine monoid `G`. The
monoidal natural endomorphisms of the underlying space of a finite-dimensional comodule are
exactly the actions of the points `A →ₐ[k] k` of `G`, and the monoidal endomorphisms of the
identity functor are exactly the actions of the points that commute with every functional under
convolution: for a group `G`, the `k`-points of its centre. This is the group by which two Satake
functors may differ locally.

* `FDComod.act_tensor`, `FDComod.act_unit`: a point acts monoidally.
* `FDComod.exists_algHom_of_monoidal`: a monoidal natural endomorphism is the action of a point.
* `FDComod.monoidalEndIdEquiv`: monoidal endomorphisms of the identity functor are the central
  points, with composition corresponding to convolution (`FDComod.monoidalEndIdEquiv_comp`).
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe u v

noncomputable section

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The coefficient of a tensor product of functionals is the product of the coefficients. -/
theorem coeffMap_tensor (M N : FDComod k A) (ξ : M →ₗ[k] k) (ζ : N →ₗ[k] k) (v : M) (w : N) :
    coeffMap (tensorObj M N) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ) (v ⊗ₜ[k] w) =
      coeffMap M ξ v * coeffMap N ζ w := by
  rw [coeffMap_apply, coeffMap_apply, coeffMap_apply]
  change TensorProduct.lid k A ((LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ).rTensor A
    (mulTensor k M N A (M.coact v ⊗ₜ[k] N.coact w))) = _
  generalize M.coact v = s
  generalize N.coact w = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul n b => simp [smul_smul, mul_comm]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hy]

/-- A multiplicative functional acts on a tensor product factor by factor. -/
theorem act_tensor (χ : A →ₐ[k] k) (M N : FDComod k A) :
    act χ.toLinearMap (tensorObj M N) =
      TensorProduct.map (act χ.toLinearMap M) (act χ.toLinearMap N) := by
  refine TensorProduct.ext' fun v w => ?_
  rw [act_apply, TensorProduct.map_tmul, act_apply, act_apply]
  change TensorProduct.rid k (M ⊗[k] N) (χ.toLinearMap.lTensor (M ⊗[k] N)
    (mulTensor k M N A (M.coact v ⊗ₜ[k] N.coact w))) = _
  generalize M.coact v = s
  generalize N.coact w = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul n b => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- A unital functional acts trivially on the unit comodule. -/
theorem act_unit (χ : A →ₐ[k] k) : act χ.toLinearMap (unitObj k A) = LinearMap.id := by
  ext
  rw [act_apply]
  simp [unitObj]

/-- A natural family of endomorphisms of the underlying spaces that is compatible with tensor
products and is the identity on the unit comodule is the action of a point. -/
theorem exists_algHom_of_monoidal (η : ∀ M : FDComod k A, M →ₗ[k] M)
    (hη : ∀ {M N : FDComod k A} (f : M ⟶ N),
      Hom.toLinearMap f ∘ₗ η M = η N ∘ₗ Hom.toLinearMap f)
    (htensor : ∀ M N : FDComod k A, η (tensorObj M N) = TensorProduct.map (η M) (η N))
    (hunit : η (unitObj k A) = LinearMap.id) :
    ∃ χ : A →ₐ[k] k, ∀ M, η M = act χ.toLinearMap M := by
  obtain ⟨φ, hφ⟩ := exists_act_eq η hη
  have h1 : φ 1 = 1 := by
    have h := LinearMap.congr_fun ((hφ _).symm.trans hunit) (1 : k)
    rw [act_apply] at h
    simpa [unitObj] using h
  have hmul : ∀ a b : A, φ (a * b) = φ a * φ b := by
    intro a b
    obtain ⟨x, hx⟩ := exists_regularSubIncl_eq (orbitSpan a)
      (fun φ _ hw => regAct_mem_orbitSpan (k := k) a φ hw) (self_mem_orbitSpan a)
    obtain ⟨y, hy⟩ := exists_regularSubIncl_eq (orbitSpan b)
      (fun φ _ hw => regAct_mem_orbitSpan (k := k) b φ hw) (self_mem_orbitSpan b)
    rw [← hx, ← hy]
    simp only [← coeffMap_counit_comp]
    rw [← coeffMap_tensor, ← apply_act, ← apply_act, ← apply_act, ← hφ, ← hφ, ← hφ, htensor]
    simp
  exact ⟨AlgHom.ofLinearMap φ h1 hmul, hφ⟩

/-- The monoidal endomorphisms of the identity functor on finite-dimensional comodules are the
points of the bialgebra that commute with every functional under convolution. -/
def monoidalEndIdEquiv :
    {χ : A →ₐ[k] k // ∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv χ.toLinearMap) ψ} ≃
      {η : 𝟭 (FDComod k A) ⟶ 𝟭 (FDComod k A) // NatTrans.IsMonoidal η} :=
  Equiv.ofBijective
    (fun χ => ⟨centralAct χ.1.toLinearMap χ.2,
      { unit := hom_ext (by
          simp only [Functor.LaxMonoidal.id_ε, Category.id_comp, toLinearMap_centralAct_app]
          exact act_unit χ.1)
        tensor := fun M N => hom_ext (by
          simp only [Functor.LaxMonoidal.id_μ, Category.id_comp, Category.comp_id,
            toLinearMap_centralAct_app]
          exact act_tensor χ.1 M N) }⟩)
    ⟨fun χ χ' h => Subtype.ext (AlgHom.toLinearMap_injective (act_injective fun M =>
        congrArg (fun e : {η : 𝟭 (FDComod k A) ⟶ 𝟭 (FDComod k A) // NatTrans.IsMonoidal η} =>
          Hom.toLinearMap (e.1.app M)) h)),
      fun η => by
        obtain ⟨η, hη⟩ := η
        have hten : ∀ M N : FDComod k A, η.app (M ⊗ N) = η.app M ⊗ₘ η.app N := fun M N => by
          simpa using hη.tensor M N
        have hone : η.app (𝟙_ (FDComod k A)) = 𝟙 _ := by simpa using hη.unit
        obtain ⟨φ, hc, hφ⟩ := exists_act_eq_of_natTrans η
        obtain ⟨χ, hχ⟩ := exists_algHom_of_monoidal (fun M => Hom.toLinearMap (η.app M))
          (fun {_ _} f => (congrArg Hom.toLinearMap (η.naturality f)).symm)
          (fun M N => congrArg Hom.toLinearMap (hten M N)) (congrArg Hom.toLinearMap hone)
        have hφχ : φ = χ.toLinearMap := act_injective fun M => (hφ M).symm.trans (hχ M)
        exact ⟨⟨χ, hφχ ▸ hc⟩, Subtype.ext (NatTrans.ext (funext fun M => hom_ext (hχ M).symm))⟩⟩

@[simp]
theorem toLinearMap_monoidalEndIdEquiv_app
    (χ : {χ : A →ₐ[k] k // ∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv χ.toLinearMap) ψ})
    (M : FDComod k A) :
    Hom.toLinearMap ((monoidalEndIdEquiv χ).1.app M) = act χ.1.toLinearMap M :=
  rfl

/-- Convolution of central points is composition of monoidal endomorphisms. -/
theorem monoidalEndIdEquiv_comp
    (χ χ' χ'' : {χ : A →ₐ[k] k // ∀ ψ : WithConv (A →ₗ[k] k), Commute (toConv χ.toLinearMap) ψ})
    (h : toConv χ''.1.toLinearMap = toConv χ.1.toLinearMap * toConv χ'.1.toLinearMap) :
    (monoidalEndIdEquiv χ'').1 = (monoidalEndIdEquiv χ').1 ≫ (monoidalEndIdEquiv χ).1 := by
  refine NatTrans.ext (funext fun M => hom_ext ?_)
  rw [NatTrans.comp_app, toLinearMap_comp, toLinearMap_monoidalEndIdEquiv_app,
    toLinearMap_monoidalEndIdEquiv_app, toLinearMap_monoidalEndIdEquiv_app]
  exact (congrArg (fun x => act (ofConv x) M) h).trans (act_mul _ _ M)

end FDComod
