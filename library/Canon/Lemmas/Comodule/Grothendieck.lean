import Canon.Lemmas.Comodule.Comonadic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The Grothendieck abelian category of all comodules

Every vector of a comodule over a coalgebra over a field lies in a finite-dimensional
subcomodule.  Hence the comodules on the coordinate spaces `kⁿ` generate, and as the forgetful
functor creates filtered colimits the category of all comodules is Grothendieck abelian.

## Main results

* `Comod.exists_stable_finite_mem`: finite-dimensional stable subspaces exhaust a comodule.
* `Comod.exists_finite_mono_mem`: every vector lies in the image of a finite-dimensional comodule.
* `Comod.instIsGrothendieckAbelian`: the category is Grothendieck abelian.
-/

open scoped TensorProduct

open CategoryTheory Limits

universe u

noncomputable section

namespace Comod

variable {k : Type u} [Field k] {A : Type u} [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- Every vector of a comodule lies in a finite-dimensional subspace stable under the coaction. -/
theorem exists_stable_finite_mem (M : Comod.{u, u, u} k A) (v : M.carrier) :
    ∃ W : Submodule k M.carrier, Module.Finite k W ∧ v ∈ W ∧
      ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A) := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := A)
  let b := Module.Free.chooseBasis k A
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right b (M.coact v)
  rw [Finsupp.sum] at hc
  let W := Submodule.span k (c '' (c.support : Set _))
  have hW : ∀ i ∈ c.support, c i ∈ W := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  refine ⟨W, Module.Finite.iff_fg.2 (Submodule.fg_span (c.support.finite_toSet.image c)), ?_, ?_⟩
  · have h := congrArg (TensorProduct.rid k M.carrier) (M.counit_apply v)
    rw [← hc] at h
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at h
    rw [← h]
    exact Submodule.sum_mem _ fun i hi => W.smul_mem _ (hW i hi)
  · suffices h : ∀ j ∈ c.support, M.coact (c j) ∈ LinearMap.range (W.subtype.rTensor A) by
      intro w hw
      refine (Submodule.span_le (p := (LinearMap.range (W.subtype.rTensor A)).comap M.coact)).2
        ?_ hw
      rintro _ ⟨j, hj, rfl⟩
      exact h j hj
    intro j hj
    classical
    let L : (M.carrier ⊗[k] A) ⊗[k] A →ₗ[k] M.carrier ⊗[k] A :=
      (TensorProduct.rid k (M.carrier ⊗[k] A)).toLinearMap ∘ₗ
        (b.coord j).lTensor (M.carrier ⊗[k] A)
    have h₁ : L (M.coact.rTensor A (M.coact v)) = M.coact (c j) := by
      rw [← hc]
      simp only [map_sum, LinearMap.rTensor_tmul, L, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' c.support j]
      simp [hj]
    have h₂ : ∀ (w : W) (z : A ⊗[k] A),
        L ((TensorProduct.assoc k M.carrier A A).symm ((w : M.carrier) ⊗ₜ[k] z)) ∈
          LinearMap.range (W.subtype.rTensor A) := by
      intro w z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        refine ⟨(b.coord j q • w) ⊗ₜ[k] p, ?_⟩
        simp [L, TensorProduct.smul_tmul']
      | add x y hx hy =>
        rw [TensorProduct.tmul_add, map_add, map_add]
        exact Submodule.add_mem _ hx hy
    rw [← h₁, ← (TensorProduct.assoc k M.carrier A A).symm_apply_apply
      (M.coact.rTensor A (M.coact v)), M.coassoc_apply, ← hc]
    simp only [map_sum, LinearMap.lTensor_tmul]
    exact Submodule.sum_mem _ fun i hi => h₂ ⟨c i, hW i hi⟩ _

/-- A stable subspace, reached by an injective map `i`, is a comodule with `i` a comodule map. -/
theorem exists_comod_of_injective (M : Comod.{u, u, u} k A) {Y : Type u} [AddCommGroup Y]
    [Module k Y] (i : Y →ₗ[k] M.carrier) (hi : Function.Injective i)
    (h : ∀ y, M.coact (i y) ∈ LinearMap.range (i.rTensor A)) :
    ∃ c : Y →ₗ[k] Y ⊗[k] A, i.rTensor A ∘ₗ c = M.coact ∘ₗ i ∧
      ((TensorProduct.assoc k Y A A).toLinearMap ∘ₗ c.rTensor A ∘ₗ c =
        (Coalgebra.comul (R := k) (A := A)).lTensor Y ∘ₗ c) ∧
      ((Coalgebra.counit (R := k) (A := A)).lTensor Y ∘ₗ c =
        (TensorProduct.mk k Y k).flip 1) := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have inj : ∀ (P : Type u) [AddCommMonoid P] [Module k P],
      Function.Injective (i.rTensor P) := fun P _ _ =>
    Function.LeftInverse.injective (g := r.rTensor P) fun x => by
      rw [← LinearMap.rTensor_comp_apply, hr, LinearMap.rTensor_id, LinearMap.id_apply]
  let c := r.rTensor A ∘ₗ M.coact ∘ₗ i
  have hc : ∀ y, i.rTensor A (c y) = M.coact (i y) := fun y => by
    obtain ⟨z, hz⟩ := h y
    simp only [c, LinearMap.comp_apply]
    rw [← hz, ← LinearMap.rTensor_comp_apply A r i, hr, LinearMap.rTensor_id, LinearMap.id_apply]
  refine ⟨c, LinearMap.ext hc, LinearMap.ext fun y => inj (A ⊗[k] A) ?_,
    LinearMap.ext fun y => inj k ?_⟩
  · have h₁ : ∀ z : (Y ⊗[k] A) ⊗[k] A, i.rTensor (A ⊗[k] A) (TensorProduct.assoc k Y A A z) =
        TensorProduct.assoc k M.carrier A A ((i.rTensor A).rTensor A z) :=
      LinearMap.congr_fun (f := i.rTensor (A ⊗[k] A) ∘ₗ (TensorProduct.assoc k Y A A).toLinearMap)
        (g := (TensorProduct.assoc k M.carrier A A).toLinearMap ∘ₗ (i.rTensor A).rTensor A)
        (TensorProduct.ext_threefold fun _ _ _ => rfl)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h₁, ← LinearMap.rTensor_comp_apply, show i.rTensor A ∘ₗ c = M.coact ∘ₗ i from
      LinearMap.ext hc, LinearMap.rTensor_comp_apply, hc, M.coassoc_apply,
      ← LinearMap.comp_apply (i.rTensor (A ⊗[k] A)), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hc]
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul]
    rw [← LinearMap.comp_apply (i.rTensor k), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hc, M.counit_apply]

/-- A comodule structure on a coordinate space, as a member of a small family. -/
abbrev CoordData (k : Type u) [Field k] (A : Type u) [AddCommMonoid A] [Module k A]
    [Coalgebra k A] : Type u :=
  Σ n : ℕ, { c : (Fin n → k) →ₗ[k] (Fin n → k) ⊗[k] A //
    ((TensorProduct.assoc k (Fin n → k) A A).toLinearMap ∘ₗ c.rTensor A ∘ₗ c =
      (Coalgebra.comul (R := k) (A := A)).lTensor (Fin n → k) ∘ₗ c) ∧
    ((Coalgebra.counit (R := k) (A := A)).lTensor (Fin n → k) ∘ₗ c =
      (TensorProduct.mk k (Fin n → k) k).flip 1) }

/-- The comodule on a coordinate space given by `d`. -/
abbrev coordComod (d : CoordData k A) : Comod.{u, u, u} k A where
  carrier := Fin d.1 → k
  coact := d.2.1
  coassoc := d.2.2.1
  counit := d.2.2.2

/-- Every vector of a comodule is in the image of an injective map from a coordinate comodule. -/
theorem exists_finite_mono_mem (M : Comod.{u, u, u} k A) (v : M.carrier) :
    ∃ (d : CoordData k A) (f : coordComod d ⟶ M),
      Function.Injective (Hom.toLinearMap f) ∧ v ∈ LinearMap.range (Hom.toLinearMap f) := by
  obtain ⟨W, hfin, hv, hW⟩ := exists_stable_finite_mem M v
  let e := (Module.finBasis k W).equivFun
  obtain ⟨c, hc, h₁, h₂⟩ := exists_comod_of_injective M (W.subtype ∘ₗ e.symm.toLinearMap)
    (Subtype.val_injective.comp e.symm.injective) fun y => by
      obtain ⟨z, hz⟩ := hW _ (e.symm y).2
      refine ⟨e.toLinearMap.rTensor A z, ?_⟩
      rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc,
        show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext; simp,
        LinearMap.comp_id]
      exact hz
  exact ⟨⟨Module.finrank k W, c, h₁, h₂⟩, ofHom _ hc.symm,
    Subtype.val_injective.comp e.symm.injective, e ⟨v, hv⟩, by simp⟩

variable (k A)

instance instHasExactFilteredColimits : AB5OfSize.{u, u} (Comod.{u, u, u} k A) := by
  have : ReflectsFiniteLimits (forget k A) :=
    ⟨fun J _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms⟩
  exact ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J (forget k A)⟩

instance instHasSeparator : HasSeparator (Comod.{u, u, u} k A) := by
  refine ⟨⟨∐ (coordComod (k := k) (A := A)), (Preadditive.isSeparator_iff _).2 fun X Y f hf => ?_⟩⟩
  refine hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨d, g, -, w, rfl⟩ := exists_finite_mono_mem X v
  classical
  have := Sigma.ι (coordComod (k := k) (A := A)) d ≫=
    hf (Sigma.desc (Pi.single (M := fun d => coordComod d ⟶ X) d g))
  rw [Sigma.ι_desc_assoc, Pi.single_eq_same, comp_zero] at this
  exact LinearMap.congr_fun (congrArg Hom.toLinearMap this) w

/-- Comodules of any dimension over a coalgebra over a field form a Grothendieck abelian
category. -/
instance instIsGrothendieckAbelian : IsGrothendieckAbelian.{u} (Comod.{u, u, u} k A) where

end Comod
