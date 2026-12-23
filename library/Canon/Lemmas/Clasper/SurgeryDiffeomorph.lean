/-
The map of surgery on a graph clasper as the inverse of a diffeomorphism onto the surgered manifold.
-/
import Canon.Lemmas.Clasper.SurgeryUnique
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Surgery on a graph clasper by a diffeomorphism onto the surgered manifold

A graph clasper `G` in `M` is tame when an orientation-preserving diffeomorphism `Φ` of `M` with the
surgered manifold `M^G` is the identity away from `G`; then `Φ⁻¹` carries the links of `M^G` that
miss the new solid tori back to `M`.  The maps obtained in this way are the ones of
`Clasper.GraphClasper.IsSurgeryMap` (`Clasper.GraphClasper.isSurgeryMap_iff_exists_diffeomorph`).
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

universe u

/-- An orientation-preserving diffeomorphism carries a result of surgery to a result of surgery; the
values on the removed cores play no role. -/
theorem IsFramedSurgery.of_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N N' : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
    [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' 1 N'] {o : Manifold.Orientation I M}
    {p : Manifold.Orientation I' N} {p' : Manifold.Orientation I' N'} {ι : Type*}
    {κ : ι → ℝ × ℂ → M} {f : M → N} {f' : M → N'} {ν : ι → ℝ × ℂ → N}
    (h : IsFramedSurgery o κ p f ν) (g : N ≃ₘ⟮I', I'⟯ N') (hg : p.Preserves p' g)
    (hf : EqOn f' (g ∘ f) (GraphClasper.tubeCores κ)ᶜ) :
    IsFramedSurgery o κ p' f' fun x => g ∘ ν x := by
  have hC := h.1.isCompact_tubeCores.isClosed.isOpen_compl
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hd : ∀ y, MDifferentiableAt I' I' g y := fun y => g.contMDiff.mdifferentiableAt (by simp)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have him : f' '' (GraphClasper.tubeCores κ)ᶜ = g '' (f '' (GraphClasper.tubeCores κ)ᶜ) :=
    hf.image_eq.trans (image_comp g f _)
  refine ⟨h0, (g.contMDiff.comp_contMDiffOn h1).congr hf, (g.injective.comp_injOn h2).congr hf.symm,
    fun q hq => ?_, fun x => g.contMDiff.comp_contMDiffOn (h4 x), fun x q hq => ?_,
    fun x x' q hq q' hq' => g.injective.eq_iff.trans (h6 x x' q hq q' hq'), fun x s hs => ?_, ?_,
    fun x t φ r hr => ?_⟩
  · exact (Manifold.Orientation.PreservesAt.comp (hg _) (h3 q hq) (hd _)
      ((h1.contMDiffAt (hC.mem_nhds hq)).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (hf.symm.eventuallyEq_of_mem (hC.mem_nhds hq))
  · exact Manifold.Orientation.PreservesAt.comp (hg _) (h5 x q hq) (hd _)
      (((h4 x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
  · exact h7 x s (g.injective.mem_set_image.1 (him ▸ hs))
  · simp_rw [image_comp]
    rw [him, ← image_iUnion, ← image_union, h8, image_univ]
    exact g.surjective.range_eq
  · rw [hf (h0.notMem_tubeCores x t ?_ ?_)]
    · exact congrArg g (h9 x t φ r hr)
    · simp [hr.1.ne']
    · simpa [abs_of_pos hr.1] using hr.2.le

/-- **The maps of surgery on a graph clasper are the inverses of the diffeomorphisms onto the
surgered manifold.**  The map `f` realises surgery on `G` inside `M` if and only if there are a
result `M'` of surgery along the framed link of `G`, in which `j` includes the complement of the
link, and an orientation-preserving diffeomorphism `Φ : M → M'`, equal to `j` outside a compact part
of the neighbourhood `N` of `G`, such that `f` is `Φ⁻¹ ∘ j` off the link. -/
theorem GraphClasper.isSurgeryMap_iff_exists_diffeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {γ : Set M} (G : GraphClasper o γ) (f : M → M) :
    G.IsSurgeryMap f ↔ ∃ (N : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M) (M' : Type u)
      (_ : TopologicalSpace M') (_ : ChartedSpace H M') (_ : IsManifold I 1 M')
      (o' : Manifold.Orientation I M') (j : M → M') (ν : Fin G.numEdges × Bool → ℝ × ℂ → M')
      (Φ : M ≃ₘ⟮I, I⟯ M'), G.IsSurgeryTube N κ ∧ IsFramedSurgery o κ o' j ν ∧ o.Preserves o' Φ ∧
        (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → Φ p = j p) ∧
        ∀ p, p ∉ tubeCores κ → f p = Φ.symm (j p) := by
  refine ⟨fun ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hf⟩, hs⟩ => ⟨N, κ, M, _, _, ‹_›, o, f, ν,
    .refl I M ∞, hκ, hs, fun x => o.preservesAt_id x, ⟨K, hK, hKN, fun p hp => (hf p hp).symm⟩,
    fun p _ => rfl⟩, ?_⟩
  rintro ⟨N, κ, M', _, _, _, o', j, ν, Φ, hκ, hs, ho, ⟨K, hK, hKN, hj⟩, hf⟩
  refine ⟨N, κ, fun x => Φ.symm ∘ ν x, hκ, ⟨K ∪ tubeCores κ, hK.union hs.1.isCompact_tubeCores,
    union_subset hKN hκ.tubeCores_subset, fun p hp => ?_⟩,
    hs.of_diffeomorph Φ.symm ho.diffeomorph_symm hf⟩
  rw [hf p fun h => hp (.inr h), ← hj p fun h => hp (.inl h), Φ.symm_apply_apply]

end Clasper
