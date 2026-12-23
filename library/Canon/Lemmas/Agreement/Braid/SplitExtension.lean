import Mathlib.GroupTheory.SemidirectProduct

/-!
# Transport of a semidirect decomposition of a surjection

A split surjection with free kernel, written as a semidirect product, keeps that structure when
source and target are replaced by isomorphic groups compatibly with the map.
-/

open Function

namespace RefAgreement.Braid

variable {A B A' B' N : Type*} [Group A] [Group B] [Group A'] [Group B'] [Group N]
  (f : A →* B) (f' : A' →* B') (α : A ≃* A') (β : B ≃* B')

/-- Surjectivity, the kernel up to isomorphism, a section and a semidirect decomposition over the
target pass along a commuting square with isomorphisms on both sides. -/
theorem split_extension_transport (h : ∀ a, f' (α a) = β (f a)) {s' : B' →* A'}
    (hs : ∀ b, f' (s' b) = b) (hker : Nonempty (N ≃* f'.ker)) {φ' : B' →* MulAut N}
    {ψ : N →* A'} (hψ : ψ.range = f'.ker) (e' : N ⋊[φ'] B' ≃* A')
    (he' : ∀ x y, e' ⟨x, y⟩ = ψ x * s' y) :
    Surjective f ∧ Nonempty (f.ker ≃* N) ∧ (∃ s : B →* A, ∀ b, f (s b) = b) ∧
      ∃ φ : B →* MulAut N, ∃ e : A ≃* N ⋊[φ] B,
        ∀ a, SemidirectProduct.rightHom (e a) = f a := by
  have hsec : ∀ b, f (α.symm (s' (β b))) = b := fun b =>
    β.injective (by rw [← h, α.apply_symm_apply, hs])
  have hk : f.ker.map α.toMonoidHom = f'.ker := by
    ext a'
    obtain ⟨a, rfl⟩ := α.surjective a'
    rw [Subgroup.mem_map_equiv, α.symm_apply_apply, MonoidHom.mem_ker, MonoidHom.mem_ker, h,
      β.map_eq_one_iff]
  obtain ⟨k⟩ := hker
  refine ⟨fun b => ⟨_, hsec b⟩,
    ⟨((α.subgroupMap f.ker).trans (MulEquiv.subgroupCongr hk)).trans k.symm⟩,
    ⟨α.symm.toMonoidHom.comp (s'.comp β.toMonoidHom), hsec⟩, φ'.comp β.toMonoidHom, ?_⟩
  let c : N ⋊[φ'.comp β.toMonoidHom] B ≃* N ⋊[φ'] B' :=
    SemidirectProduct.congr (MulEquiv.refl N) β fun _ => rfl
  refine ⟨((c.trans e').trans α.symm).symm, fun a => ?_⟩
  obtain ⟨x, rfl⟩ := ((c.trans e').trans α.symm).surjective a
  rw [MulEquiv.symm_apply_apply]
  refine β.injective ?_
  rw [← h]
  change β x.right = f' (α (α.symm (e' (c x))))
  rw [α.apply_symm_apply, show c x = ⟨x.left, β x.right⟩ from rfl, he', map_mul, hs,
    show f' (ψ x.left) = 1 from (hψ ▸ ⟨x.left, rfl⟩ : ψ x.left ∈ f'.ker), one_mul]

end RefAgreement.Braid
