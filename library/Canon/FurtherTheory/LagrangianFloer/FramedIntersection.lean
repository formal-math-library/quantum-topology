/-
The intersection of the framed Lagrangians of a Heegaard splitting.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ExplicitPair
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedChart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Chart

/-!
# The intersection of the framed Lagrangians

The framed Lagrangians of a Heegaard splitting meet in the tuples of matrices which come from
representations of the groups of both handlebodies.

## Main definitions

* `FurtherTheory.LagrangianFloer.FramedLagrangians.intersection`: the space of these tuples.
* `FurtherTheory.LagrangianFloer.FramedLagrangians.ofMatrices`: its embedding in the symplectic
  manifold.
-/

open Set Topology FarTopology.SkeinFloer Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.FramedLagrangians

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)

/-- The intersection of the two Lagrangians, as a space of tuples of matrices: the tuples which come
from representations of the groups of both handlebodies. -/
abbrev intersection : TopCat.{0} :=
  TopCat.of ↥(factoringTuples ((inclusionMap inter_subset_left _).comp L.generators.toMonoidHom) ∩
    factoringTuples ((inclusionMap inter_subset_right _).comp L.generators.toMonoidHom))

/-- The point of the intersection with given matrices: the class of the twisted representation of
the group of `Σ# ∖ {w}` with these matrices and a fixed last pair. -/
def ofMatrices (x : L.intersection) : L.ambient :=
  L.classOf (exists_matrices_eq L.sumGenerators
    (stabilise_mem_twistedRepresentations x.2.1.1.1 x.2.1.1.2)).choose

variable {L} in
/-- The class is that of every representation with these matrices. -/
theorem ofMatrices_eq {x : L.intersection} {ρ : TwistedRep L.sumGenerators}
    (hρ : ρ.matrices = stabilise x.1) : L.ofMatrices x = L.classOf ρ :=
  congrArg L.classOf (matrices_injective ((exists_matrices_eq L.sumGenerators
    (stabilise_mem_twistedRepresentations x.2.1.1.1 x.2.1.1.2)).choose_spec.trans hρ.symm))

/-- **The explicit chart of the symplectic manifold.**  When a symplectic manifold with two
Lagrangians is embedded onto the tuples near the representations of the closed surface, with the
Lagrangians onto the tuples which come from the handlebodies, then it is an open part of the twisted
character variety which contains the framed Lagrangians. -/
theorem exists_isOpenEmbedding {A : LagrangianPair (g * 3)} {m : A.ambient → SurfaceTuple g}
    (hm : IsSmoothEmbedding 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) ω m)
    (hm' : range m = twistedNeighbourhood g)
    (hf : ∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) x),
      A.form x ![v, w] = twistedSurfaceForm stabilise (m x)
        (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x v)
        (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x w))
    (h₀ : A.fst.carrier = m ⁻¹' factoringTuples
      ((inclusionMap inter_subset_left _).comp L.generators.toMonoidHom))
    (h₁ : A.snd.carrier = m ⁻¹' factoringTuples
      ((inclusionMap inter_subset_right _).comp L.generators.toMonoidHom)) :
    ∃ (j : L.intersection → A.ambient) (ι : A.ambient → L.ambient), IsIntersection A j ∧
      (∀ x, m (j x) = x) ∧ ι ∘ j = L.ofMatrices ∧ IsOpenEmbedding ι ∧
      IsLocalDiffeomorph 𝓘(ℂ, Coord (g * 3) × Coord (g * 3))
        𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) ω ι ∧
      (∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) x),
        L.form (ι x) ![mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3))
            𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) ι x v,
          mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3))
            𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) ι x w] = A.form x ![v, w]) ∧
      ι '' A.fst.carrier = L.fst.carrier ∧ ι '' A.snd.carrier = L.snd.carrier := by
  have hmem : ∀ x, m x ∈ twistedNeighbourhood g := fun x => hm' ▸ mem_range_self x
  choose r hr using fun x => exists_matrices_eq L.sumGenerators
    (stabilise_mem_twistedRepresentations (hmem x).1 (hmem x).2)
  obtain ⟨h1, h2, h3⟩ := isOpenEmbedding_classOf L.isTwistedCharacterVariety hm hm' hr
  let j : L.intersection → A.ambient := fun x =>
    hm.isEmbedding.toHomeomorph.symm ⟨x, hm' ▸ x.2.1.1⟩
  have hj : ∀ x, m (j x) = x := fun x => congrArg Subtype.val
    (hm.isEmbedding.toHomeomorph.apply_symm_apply ⟨(x : SurfaceTuple g), hm' ▸ x.2.1.1⟩)
  refine ⟨j, L.classOf ∘ r, ⟨hm.isEmbedding.toHomeomorph.symm.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal.codRestrict _ fun x => hm' ▸ x.2.1.1), ?_⟩, hj,
    funext fun x => (ofMatrices_eq ((hr _).trans (congrArg _ (hj x)))).symm, h1, h2,
    fun x v w => (h3 x v w).trans (hf x v w).symm, (congrArg _ h₀).trans (L.image_fst hm' hr),
    (congrArg _ h₁).trans (L.image_snd hm' hr)⟩
  rw [h₀, h₁, ← preimage_inter]
  refine Set.ext fun x => ⟨?_, fun hx => ⟨⟨m x, hx⟩, hm.isEmbedding.injective (hj _)⟩⟩
  rintro ⟨y, rfl⟩
  rw [mem_preimage, hj]
  exact y.2

/-- The tuples are the intersection of the two Lagrangians. -/
theorem isIntersection : IsIntersection L.toLagrangianPair L.ofMatrices := by
  obtain ⟨A, m, hm, hm', hf, h₀, h₁⟩ := exists_explicitPair h _ L.generators
  obtain ⟨j, ι, hj, -, hι, ho, -, -, h₀, h₁⟩ := L.exists_isOpenEmbedding hm hm' hf h₀ h₁
  rw [← hι]
  exact ⟨ho.isEmbedding.comp hj.isEmbedding,
    by rw [range_comp, hj.range_eq, image_inter ho.injective, h₀, h₁]⟩

end FurtherTheory.LagrangianFloer.FramedLagrangians

end
