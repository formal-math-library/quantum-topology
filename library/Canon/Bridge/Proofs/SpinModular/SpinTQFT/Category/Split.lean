/-
Spin linked bordisms split along a disjoint union.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Restriction
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Sum
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Reparam

/-!
# Splitting

A spin linked bordism on a disjoint union of two linked bordisms without links is the disjoint
union of its restrictions, the outgoing parts with the restricted spin structures.

## Main results

* `Canon.SpinLinkedBordism.exists_split`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle
open BordismB.ExtendedSpinSurface (SpinIso)

noncomputable section

namespace Canon.SpinLinkedBordism

variable {S S' : BordismB.ExtendedSpinSurface} {T T' : BordismB.ExtendedSurface}
  {σ : _root_.Manifold.RigidSpinStructure (T.sum T').surface.orientation}

/-- **A spin linked bordism on a disjoint union is the disjoint union of its restrictions.** -/
theorem exists_split (M : SpinLinkedBordism (S.disjointUnion S') ⟨T.sum T', σ⟩)
    (m₁ : LinkedBordism S.toExtendedSurface.toOther T.toOther)
    (m₂ : LinkedBordism S'.toExtendedSurface.toOther T'.toOther) (h₁ : m₁.link.support = ∅)
    (h₂ : m₂.link.support = ∅) (hM : M.toLinkedBordism = m₁.sumOver m₂) :
    ∃ (σ₁ : _root_.Manifold.RigidSpinStructure T.surface.orientation)
      (σ₂ : _root_.Manifold.RigidSpinStructure T'.surface.orientation)
      (M₁ : SpinLinkedBordism S ⟨T, σ₁⟩) (M₂ : SpinLinkedBordism S' ⟨T', σ₂⟩)
      (g : SpinIso ((BordismB.ExtendedSpinSurface.mk T σ₁).disjointUnion ⟨T', σ₂⟩) ⟨T.sum T', σ⟩),
      M₁.toLinkedBordism = m₁ ∧ M₂.toLinkedBordism = m₂ ∧ g.toDiffeomorph = Diffeomorph.refl (𝓡 2) _ ∞ ∧
        ((M₁.sum M₂).postcomp g).IsEquivalent M := by
  obtain ⟨L, q, hi, ho, ht⟩ := M
  obtain rfl : L = m₁.sumOver m₂ := hM
  let q₁ := _root_.Manifold.RigidSpinStructure.comap (m₁.preserves_sumInlFree m₂)
    (m₁.contMDiff_sumInlFree m₂) q
  let q₂ := _root_.Manifold.RigidSpinStructure.comap (m₁.preserves_sumInrFree m₂)
    (m₁.contMDiff_sumInrFree m₂) q
  have htw : ∀ {A B : ExtendedSurface} (L : LinkedBordism A B), L.link.support = ∅ →
      L.link.image = ∅ := fun L h => by rw [FramedLink.image, h, image_empty]
  let M₁ : SpinLinkedBordism S ⟨T, m₁.restrictOut q₁⟩ :=
    { toLinkedBordism := m₁
      spin := q₁
      restricts_in := (comap_frames_sum _ _ _ _ (m₁.push_sumInlFree_inFreeFrame m₂)).symm.trans
        ((congrArg (PathTransport.comap · _) hi).trans
          (BordismB.ExtendedSpinSurface.comap_inl_disjointUnion S S'))
      restricts_out := rfl
      twisted := fun x hx => absurd hx (by rw [htw m₁ h₁]; exact notMem_empty x) }
  let M₂ : SpinLinkedBordism S' ⟨T', m₂.restrictOut q₂⟩ :=
    { toLinkedBordism := m₂
      spin := q₂
      restricts_in := (comap_frames_sum _ _ _ _ (m₁.push_sumInrFree_inFreeFrame m₂)).symm.trans
        ((congrArg (PathTransport.comap · _) hi).trans
          (BordismB.ExtendedSpinSurface.comap_inr_disjointUnion S S'))
      restricts_out := rfl
      twisted := fun x hx => absurd hx (by rw [htw m₂ h₂]; exact notMem_empty x) }
  have key : ∀ σ' (_ : σ' = ((BordismB.ExtendedSpinSurface.mk T (m₁.restrictOut q₁)).disjointUnion
      ⟨T', m₂.restrictOut q₂⟩).spin) (K : SpinLinkedBordism (S.disjointUnion S') ⟨T.sum T', σ'⟩)
      (h : K.toLinkedBordism = (M₁.sum M₂).toLinkedBordism),
      HEq K.spin (M₁.sum M₂).spin → ∃ g : SpinIso ((BordismB.ExtendedSpinSurface.mk T (m₁.restrictOut q₁)).disjointUnion ⟨T', m₂.restrictOut q₂⟩) ⟨T.sum T', σ'⟩,
        g.toDiffeomorph = Diffeomorph.refl (𝓡 2) _ ∞ ∧ ((M₁.sum M₂).postcomp g).IsEquivalent K := by
    rintro _ rfl ⟨K, r, _, _, _⟩ h e
    obtain rfl : K = (M₁.sum M₂).toLinkedBordism := h
    obtain rfl := eq_of_heq e
    exact ⟨SpinIso.refl _, rfl, postcomp_refl _⟩
  have hσ := BordismB.ExtendedSpinSurface.eq_disjointUnion_spin ⟨T, m₁.restrictOut q₁⟩
    ⟨T', m₂.restrictOut q₂⟩ (σ := σ)
      ((congrArg (PathTransport.comap · _) ho).symm.trans
        (comap_frames_sum _ _ _ _ (m₁.push_sumInlFree_outFreeFrame m₂)))
      ((congrArg (PathTransport.comap · _) ho).symm.trans
        (comap_frames_sum _ _ _ _ (m₁.push_sumInrFree_outFreeFrame m₂)))
  obtain ⟨g, hg, he⟩ := key σ hσ ⟨m₁.sumOver m₂, q, hi, ho, ht⟩ rfl
    (heq_of_eq ((existsUnique_sum M₁ M₂).choose_spec.2 q ⟨rfl, rfl⟩))
  exact ⟨_, _, M₁, M₂, g, rfl, rfl, hg, he⟩

end Canon.SpinLinkedBordism

end
