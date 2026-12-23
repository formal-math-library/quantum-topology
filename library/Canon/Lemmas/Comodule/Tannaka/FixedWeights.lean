/-
Endomorphisms of a group that fix every representation up to isomorphism, on a torus.
-/
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Comodule.WeightDecomposition

/-!
# Weights and endomorphisms fixing every comodule

Let `φ` be an endomorphism of the bialgebra `A` that maps the torus `τ : A → k[X]` to itself by
`f` on characters.  If it fixes every member of a family of comodules up to isomorphism and `f`
preserves an order for which each member has a top weight, then `f` fixes the top weights; if
these generate `X`, then `f` is the identity.  This is how an autoequivalence of representations
that fixes all highest weights is seen to act trivially on the torus of a pinning.

## Main results

* `FDComod.weightSpace_ne_bot_of_iso`: isomorphic comodules have the same weights.
* `FDComod.apply_eq_self_of_topWeight`: the map on characters fixes a top weight.
* `FDComod.eq_id_of_forall_iso_corestrict`: it is the identity when top weights generate.
-/

open scoped TensorProduct

open CategoryTheory

universe u v w

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Bialgebra k A] {X : Type w}
  [AddCommGroup X] (τ : A →ₐc[k] AddMonoidAlgebra k X)

/-- Isomorphic comodules have the same weights. -/
theorem weightSpace_ne_bot_of_iso {M N : FDComod k A} (e : M ≅ N) {χ : X}
    (h : weightSpace τ M χ ≠ ⊥) : weightSpace τ N χ ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let g := Hom.toLinearMap e.hom
  have hg : g v ≠ 0 := by
    intro hzero
    apply hv0
    have hid := congrArg (fun q => Hom.toLinearMap q v) e.hom_inv_id
    simp only [toLinearMap_comp, toLinearMap_id, LinearMap.comp_apply,
      LinearMap.id_apply] at hid
    rw [← hid]
    exact (congrArg _ hzero).trans (map_zero _)
  refine (Submodule.ne_bot_iff _).2 ⟨g v, ?_, hg⟩
  rw [mem_weightSpace]
  rw [Hom.comm_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, mem_weightSpace.1 hv,
    LinearMap.rTensor_tmul]

variable {τ} {φ : A →ₐc[k] A} {f : X →+ X}
  (hφ : ∀ a, τ (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (τ a))

include hφ in
/-- Corestriction along `φ` moves weights by `f`. -/
theorem weightSpace_corestrictObj_ne_bot {M : FDComod k A} {χ : X}
    (h : weightSpace τ M χ ≠ ⊥) :
    weightSpace τ (corestrictObj φ.toCoalgHom M) (f χ) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine (Submodule.ne_bot_iff _).2 ⟨v, ?_, hv0⟩
  rw [mem_weightSpace]
  have hcomp : τ.toCoalgHom.toLinearMap ∘ₗ φ.toCoalgHom.toLinearMap =
      (AddMonoidAlgebra.mapDomainBialgHom k f).toCoalgHom.toLinearMap ∘ₗ
        τ.toCoalgHom.toLinearMap :=
    LinearMap.ext hφ
  change τ.toCoalgHom.toLinearMap.lTensor M (φ.toCoalgHom.toLinearMap.lTensor M (M.coact v)) = _
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_comp,
    LinearMap.comp_apply, mem_weightSpace.1 hv, LinearMap.lTensor_tmul]
  congr 1
  change AddMonoidAlgebra.mapDomainBialgHom k f (AddMonoidAlgebra.single χ 1) = _
  simp

variable {r : X → X → Prop} [Std.Antisymm r]

include hφ in
/-- If `φ` fixes `M` up to isomorphism, `f` fixes a top weight of `M` for an order it
preserves. -/
theorem apply_eq_self_of_topWeight (hf : Function.Injective f)
    (hmono : ∀ x y, r x y → r (f x) (f y)) {M : FDComod k A}
    (e : Nonempty (corestrictObj φ.toCoalgHom M ≅ M)) {μ : X} (hμ : weightSpace τ M μ ≠ ⊥)
    (htop : ∀ χ, weightSpace τ M χ ≠ ⊥ → r χ μ) : f μ = μ := by
  obtain ⟨e⟩ := e
  have hmaps : Set.MapsTo f {χ | weightSpace τ M χ ≠ ⊥} {χ | weightSpace τ M χ ≠ ⊥} :=
    fun _ hχ => weightSpace_ne_bot_of_iso τ e (weightSpace_corestrictObj_ne_bot hφ hχ)
  obtain ⟨ν, hν, hνμ⟩ :=
    ((finite_setOf_weightSpace_ne_bot τ M).injOn_iff_bijOn_of_mapsTo hmaps).1
      hf.injOn |>.surjOn hμ
  refine antisymm (r := r) (htop _ (hmaps hμ)) ?_
  have h := hmono _ _ (htop ν hν)
  rwa [hνμ] at h

include hφ in
/-- **Fixing every comodule forces the identity on the torus.**  If `φ` fixes a family of
comodules whose top weights generate `X` and `f` preserves the order, then `f` is the identity. -/
theorem eq_id_of_forall_iso_corestrict (hf : Function.Injective f)
    (hmono : ∀ x y, r x y → r (f x) (f y)) {ι : Type*} (L : ι → FDComod k A) (μ : ι → X)
    (hiso : ∀ j, Nonempty (corestrictObj φ.toCoalgHom (L j) ≅ L j))
    (hμ : ∀ j, weightSpace τ (L j) (μ j) ≠ ⊥)
    (htop : ∀ j χ, weightSpace τ (L j) χ ≠ ⊥ → r χ (μ j))
    (hgen : AddSubgroup.closure (Set.range μ) = ⊤) : f = AddMonoidHom.id X := by
  refine AddMonoidHom.eq_of_eqOn_dense hgen ?_
  rintro _ ⟨j, rfl⟩
  exact apply_eq_self_of_topWeight hφ hf hmono (hiso j) (hμ j) (htop j)

end FDComod
