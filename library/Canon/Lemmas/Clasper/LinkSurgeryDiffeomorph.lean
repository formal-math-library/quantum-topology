/-
The result of surgery from a link, by a diffeomorphism onto the surgered manifold.
-/
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.SurgeryDiffeomorph

/-!
# Surgery on a link by a diffeomorphism onto the surgered manifold

Habiro defines the result of surgery from a link `γ` on a tame clasper `G` as `Φ⁻¹(γ^G)`, where
`γ^G` is `γ` in the surgered manifold `M^G` and `Φ : M → M^G` is an orientation-preserving
diffeomorphism that is the identity away from `G`.  The relation `Clasper.Link.IsSurgery` says this:
`Clasper.Link.isSurgery_iff_exists_diffeomorph`.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper.Link

universe u

/-- **The result of surgery on a graph clasper is the preimage of the link in the surgered
manifold.**  The link `γ'` is a result of surgery on `G` from `γ` if and only if there are a result
`M'` of surgery along the framed link of `G`, in which `j` includes the complement of the framed
link, and an orientation-preserving diffeomorphism `Φ : M → M'`, equal to `j` outside a compact part
of the neighbourhood `N` of `G`, that takes `γ'` to the link `j ∘ γ` in `M'`. -/
theorem isSurgery_iff_exists_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {a c : ℕ}
    {P : Fin a × Bool → M} {γ γ' : Link I M P c} {G : GraphClasper o γ.carrier} :
    γ.IsSurgery G γ' ↔ ∃ (N : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M) (M' : Type u)
      (_ : TopologicalSpace M') (_ : ChartedSpace H M') (_ : IsManifold I 1 M')
      (o' : Manifold.Orientation I M') (j : M → M') (ν : Fin G.numEdges × Bool → ℝ × ℂ → M')
      (Φ : M ≃ₘ⟮I, I⟯ M'), G.IsSurgeryTube N κ ∧ IsFramedSurgery o κ o' j ν ∧ o.Preserves o' Φ ∧
        (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → Φ p = j p) ∧
        (∀ i t, Φ (γ'.arc i t) = j (γ.arc i t)) ∧ ∀ i s, Φ (γ'.toFun i s) = j (γ.toFun i s) := by
  constructor
  · rintro ⟨f, hf, harc, hcircle⟩
    obtain ⟨N, κ, M', _, _, _, o', j, ν, Φ, hκ, hs, ho, hK, hf⟩ :=
      (G.isSurgeryMap_iff_exists_diffeomorph f).1 hf
    have h {p : M} (hp : p ∈ γ.carrier) : Φ (f p) = j p := by
      rw [hf p (hκ.subset_compl_tubeCores hp), Φ.apply_symm_apply]
    exact ⟨N, κ, M', _, _, _, o', j, ν, Φ, hκ, hs, ho, hK,
      fun i t => by rw [harc, h (γ.arc_mem_carrier i t)],
      fun i s => by rw [hcircle, h (.inr (mem_iUnion.2 ⟨i, s, rfl⟩))]⟩
  · rintro ⟨N, κ, M', _, _, _, o', j, ν, Φ, hκ, hs, ho, hK, harc, hcircle⟩
    exact ⟨fun p => Φ.symm (j p), (G.isSurgeryMap_iff_exists_diffeomorph _).2
      ⟨N, κ, M', _, _, _, o', j, ν, Φ, hκ, hs, ho, hK, fun _ _ => rfl⟩,
      fun i t => (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm (harc i t)),
      fun i s => (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm (hcircle i s))⟩

end Clasper.Link
