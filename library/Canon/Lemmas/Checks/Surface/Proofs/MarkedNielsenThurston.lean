/-
The two definitions of pseudo-Anosov mapping classes agree on closed surfaces with marked points.
-/
import Canon.Lemmas.Checks.Surface.Proofs.InteriorClasses
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.ReduciblePower
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.FoliationPseudoAnosov

/-!
# Pseudo-Anosov classes of closed surfaces with marked points

On a closed surface with marked points a class is pseudo-Anosov, in the sense of
`Surface.Mod.IsPseudoAnosov`, when it is neither reducible nor periodic.  The other definition asks
for a homeomorphism of the complement of the marked points, isotopic to the restriction of the
diffeomorphism, that stretches a pair of measured foliations.  When the complement has negative
Euler characteristic, the two agree.

## Main results

* `Checks.NielsenThurston.isPseudoAnosov_iff_restrict_compl`: a class of a surface with marked
  points and its restriction to their complement.
* `Checks.NielsenThurston.isPseudoAnosov_iff_exists_isPseudoAnosovMap_compl`: the two definitions
  agree.
-/

open Set Function Topology Manifold TopologicalSpace Surface Published.Links.PseudoAnosov
open scoped Manifold ContDiff

noncomputable section

namespace Checks.NielsenThurston

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : Manifold.Orientation (𝓡 2) M} {P : Set M} {U : Opens M} {g : ℕ} {ψ : diffeoGroup o P}

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] in
/-- The complement of the marked points of a closed surface is a punctured surface. -/
theorem isPuncturedSurface_compl (hM : IsOfType M g 0 0) (hP : P.Finite) (hU : (U : Set M) = Pᶜ) :
    IsPuncturedSurface (Subtype.val : U → M) g P.ncard := by
  have h : (range (Subtype.val : U → M))ᶜ = P := by
    rw [Subtype.range_coe_subtype]
    exact (congrArg compl hU).trans (compl_compl P)
  exact ⟨hM, U.2.isOpenEmbedding_subtypeVal, by rwa [h], by rw [h]⟩

/-- On a closed surface with marked points, the class of a diffeomorphism is pseudo-Anosov exactly
when the class of its restriction to the complement of the marked points is. -/
theorem isPseudoAnosov_iff_restrict_compl (hM : IsOfType M g 0 0) (hP : P.Finite)
    (hU : (U : Set M) = Pᶜ) {k : diffeoGroup (o.restrictOpens U) (∅ : Set U)}
    (hk : ∀ x, ((k : U ≃ₜ U) x : M) = (ψ : M ≃ₜ M) x) :
    Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Mod o P) ↔
      Mod.IsPseudoAnosov (QuotientGroup.mk k : Mod (o.restrictOpens U) (∅ : Set U)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) M
  have hU' : (U : Set M) = (𝓡 2).interior M \ P := by
    rw [hU, ModelWithCorners.interior_eq_univ, compl_eq_univ_sdiff]
  have hper : Mod.IsPeriodic (QuotientGroup.mk ψ : Mod o P) ↔
      Mod.IsPeriodic (QuotientGroup.mk k : Mod (o.restrictOpens U) (∅ : Set U)) := by
    refine ⟨isPeriodic_restrict hU' hk, fun h => ?_⟩
    obtain ⟨r, hr, -⟩ := Published.Links.PseudoAnosov.exists_restrict (o := o) hU
    refine isPeriodic_of_restrict hP hU hr ?_
    rwa [show r ψ = k from Subtype.ext (Homeomorph.ext fun x => Subtype.ext (by rw [hr, hk]; rfl))]
  have hred : Mod.IsReducible (QuotientGroup.mk ψ : Mod o P) ↔
      Mod.IsReducible (QuotientGroup.mk k : Mod (o.restrictOpens U) (∅ : Set U)) :=
    ⟨isReducible_restrict hU' hk, isReducible_of_restrict hU' hk⟩
  unfold Mod.IsPseudoAnosov
  rw [hper, hred]
  have hint : IsOfType U g 0 P.ncard :=
    (isPuncturedSurface_compl hM hP hU).isOfType
  exact ⟨fun h => ⟨⟨g, 0, _, hint⟩, finite_empty, empty_subset _, h.2.2.2⟩,
    fun h => ⟨⟨g, 0, 0, hM⟩, hP, by rw [ModelWithCorners.interior_eq_univ]; exact subset_univ P,
      h.2.2.2⟩⟩

/-- **The two definitions of pseudo-Anosov classes agree on closed surfaces with marked points.**
Let `M` be a closed oriented surface of genus `g` with a finite non-empty set `P` of marked points,
whose complement `U` has negative Euler characteristic.  The class of a diffeomorphism of `(M, P)`
is neither reducible nor periodic exactly when its restriction to `U` is isotopic to a homeomorphism
that stretches a pair of measured foliations. -/
theorem isPseudoAnosov_iff_exists_isPseudoAnosovMap_compl (hM : IsOfType M g 0 0)
    (hP : 0 < P.ncard) (hgP : 2 < 2 * g + P.ncard) (hU : (U : Set M) = Pᶜ) (ψ : diffeoGroup o P)
    {k : U ≃ₜ U} (hk : ∀ x, (k x : M) = (ψ : M ≃ₜ M) x) :
    Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Mod o P) ↔
      ∃ θ : U ≃ₜ U, k.IsotopicB θ ∧ IsPseudoAnosovMap (Subtype.val : U → M) θ := by
  have hι := isPuncturedSurface_compl hM (finite_of_ncard_pos hP) hU
  have hU' : (U : Set M) = (𝓡 2).interior M \ P := by
    rw [hU, ModelWithCorners.interior_eq_univ, compl_eq_univ_sdiff]
  have hk' : k ∈ diffeoGroup (o.restrictOpens U) (∅ : Set U) :=
    (smoothIsotopicThrough_restrict hU' (.refl (diffeoGroup_le ψ.2) ψ.2.1.1.1) hk hk).mem_left
  rw [isPseudoAnosov_iff_restrict_compl hM (finite_of_ncard_pos hP) hU (k := ⟨k, hk'⟩) hk,
    ← hι.isHomotopicallyAperiodic_iff_isPseudoAnosov hP hgP,
    MixedLemmas.isHomotopicallyAperiodic_iff_exists_isPseudoAnosovMap hι hP hgP]

end Checks.NielsenThurston
