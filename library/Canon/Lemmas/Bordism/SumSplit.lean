/-
Diffeomorphisms of disjoint unions which respect the summands.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Splitting a diffeomorphism of disjoint unions

A diffeomorphism `f : M ⊔ N ≃ M' ⊔ N'` which carries `M` into `M'`, and whose inverse carries
`M'` into `M`, is the disjoint union of a diffeomorphism `M ≃ M'` and a diffeomorphism
`N ≃ N'`.  When `M` and `M'` are connected it is enough that `f` carries one point of `M` into
`M'`.

## Main results

* `Diffeomorph.exists_sumCongr_of_forall_mem_range_inl`: the splitting, for manifolds over any
  model.
* `Diffeomorph.exists_sumCongr_of_mem_range_inl`: the same for connected `M` and `M'`, from one
  point.
* `BordismB.ClosedOrientedManifold.exists_sumCongr_of_mem_range_inl`: for closed oriented
  manifolds the two pieces of an orientation-preserving diffeomorphism preserve orientation.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

/-- A continuous map from a connected space to a disjoint union which takes one value in the
left summand takes all its values there. -/
theorem Continuous.mem_range_inl_of_connectedSpace {X A B : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] [ConnectedSpace X] {g : X → A ⊕ B}
    (hg : Continuous g) {x₀ : X} (h₀ : g x₀ ∈ range (Sum.inl : A → A ⊕ B)) (x : X) :
    g x ∈ range (Sum.inl : A → A ⊕ B) :=
  (isPreconnected_range hg).subset_isClopen ⟨isClosed_range_inl, isOpen_range_inl⟩
    ⟨g x₀, mem_range_self x₀, h₀⟩ (mem_range_self x)

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {J : ModelWithCorners 𝕜 E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N']
  {n : WithTop ℕ∞}

/-- A diffeomorphism `M ⊔ N ≃ M' ⊔ N'` which carries `M` into `M'`, and whose inverse carries
`M'` into `M`, is the disjoint union of a diffeomorphism `M ≃ M'` and a diffeomorphism
`N ≃ N'`. -/
theorem exists_sumCongr_of_forall_mem_range_inl (f : Diffeomorph I J (M ⊕ N) (M' ⊕ N') n)
    (h : ∀ x : M, f (Sum.inl x) ∈ range (Sum.inl : M' → M' ⊕ N'))
    (h' : ∀ y : M', f.symm (Sum.inl y) ∈ range (Sum.inl : M → M ⊕ N)) :
    ∃ (f₁ : Diffeomorph I J M M' n) (f₂ : Diffeomorph I J N N' n), f = f₁.sumCongr f₂ := by
  have hN : ∀ x : N, f (Sum.inr x) ∈ range (Sum.inr : N' → M' ⊕ N') := by
    intro x
    rcases hfx : f (Sum.inr x) with y | y
    · obtain ⟨z, hz⟩ := h' y
      rw [← hfx, f.symm_apply_apply] at hz
      exact absurd hz Sum.inl_ne_inr
    · exact ⟨y, rfl⟩
  have hN' : ∀ y : N', f.symm (Sum.inr y) ∈ range (Sum.inr : N → M ⊕ N) := by
    intro y
    rcases hfy : f.symm (Sum.inr y) with x | x
    · obtain ⟨z, hz⟩ := h x
      rw [← hfy, f.apply_symm_apply] at hz
      exact absurd hz Sum.inl_ne_inr
    · exact ⟨x, rfl⟩
  choose a ha using h
  choose b hb using h'
  choose c hc using hN
  choose d hd using hN'
  have ha' : (Sum.inl : M' → M' ⊕ N') ∘ a = f ∘ Sum.inl := funext ha
  have hb' : (Sum.inl : M → M ⊕ N) ∘ b = f.symm ∘ Sum.inl := funext hb
  have hc' : (Sum.inr : N' → M' ⊕ N') ∘ c = f ∘ Sum.inr := funext hc
  have hd' : (Sum.inr : N → M ⊕ N) ∘ d = f.symm ∘ Sum.inr := funext hd
  refine ⟨⟨⟨a, b, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩, ⟨⟨c, d, fun x => ?_, fun y => ?_⟩, ?_, ?_⟩,
    ?_⟩
  · exact Sum.inl_injective (by rw [hb, ha, f.symm_apply_apply])
  · exact Sum.inl_injective (by rw [ha, hb, f.apply_symm_apply])
  · exact contMDiff_of_contMDiff_inl (N' := N') (ha' ▸ f.contMDiff.comp ContMDiff.inl)
  · exact contMDiff_of_contMDiff_inl (N' := N) (hb' ▸ f.symm.contMDiff.comp ContMDiff.inl)
  · exact Sum.inr_injective (by rw [hd, hc, f.symm_apply_apply])
  · exact Sum.inr_injective (by rw [hc, hd, f.apply_symm_apply])
  · exact contMDiff_of_contMDiff_inr (N := M') (hc' ▸ f.contMDiff.comp ContMDiff.inr)
  · exact contMDiff_of_contMDiff_inr (N := M) (hd' ▸ f.symm.contMDiff.comp ContMDiff.inr)
  · ext (x | x)
    · exact (ha x).symm
    · exact (hc x).symm

/-- A diffeomorphism `M ⊔ N ≃ M' ⊔ N'` with `M` and `M'` connected which carries one point of
`M` into `M'` is the disjoint union of a diffeomorphism `M ≃ M'` and a diffeomorphism
`N ≃ N'`. -/
theorem exists_sumCongr_of_mem_range_inl [ConnectedSpace M] [ConnectedSpace M']
    (f : Diffeomorph I J (M ⊕ N) (M' ⊕ N') n) {x₀ : M}
    (h₀ : f (Sum.inl x₀) ∈ range (Sum.inl : M' → M' ⊕ N')) :
    ∃ (f₁ : Diffeomorph I J M M' n) (f₂ : Diffeomorph I J N N' n), f = f₁.sumCongr f₂ := by
  obtain ⟨y₀, hy₀⟩ := h₀
  refine exists_sumCongr_of_forall_mem_range_inl f
    (fun x => (f.continuous.comp continuous_inl).mem_range_inl_of_connectedSpace ⟨y₀, hy₀⟩ x)
    (fun y => (f.symm.continuous.comp continuous_inl).mem_range_inl_of_connectedSpace
      (x₀ := y₀) ⟨x₀, ?_⟩ y)
  rw [Function.comp_apply, hy₀, f.symm_apply_apply]

end Diffeomorph

namespace BordismB

namespace ClosedOrientedManifold

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- An orientation-preserving diffeomorphism `M ⊔ N ≃ M' ⊔ N'` of closed oriented manifolds with
`M` and `M'` connected which carries one point of `M` into `M'` is the disjoint union of an
orientation-preserving diffeomorphism `M ≃ M'` and an orientation-preserving diffeomorphism
`N ≃ N'`. -/
theorem exists_sumCongr_of_mem_range_inl [ConnectedSpace M.carrier] [ConnectedSpace M'.carrier]
    (f : (M.sum N).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M'.sum N').carrier)
    (hf : (M.sum N).orientation.Preserves (M'.sum N').orientation f) {x₀ : M.carrier}
    (h₀ : f (Sum.inl x₀) ∈ range (Sum.inl : M'.carrier → M'.carrier ⊕ N'.carrier)) :
    ∃ (f₁ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M'.carrier) (f₂ : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier),
      M.orientation.Preserves M'.orientation f₁ ∧ N.orientation.Preserves N'.orientation f₂ ∧
        f = sumCongr f₁ f₂ := by
  obtain ⟨f₁, f₂, rfl⟩ := Diffeomorph.exists_sumCongr_of_mem_range_inl
    (M := M.carrier) (N := N.carrier) (M' := M'.carrier) (N' := N'.carrier) f h₀
  have h := (Manifold.Orientation.preserves_sum_iff M.orientation N.orientation
    (M'.orientation.sum N'.orientation) (f₁.sumCongr f₂)).1 hf
  exact ⟨f₁, f₂,
    (Manifold.Orientation.preserves_inl_comp_iff M'.orientation N'.orientation M.orientation
      f₁).1 h.1,
    (Manifold.Orientation.preserves_inr_comp_iff M'.orientation N'.orientation N.orientation
      f₂).1 h.2, rfl⟩

end ClosedOrientedManifold

end BordismB
