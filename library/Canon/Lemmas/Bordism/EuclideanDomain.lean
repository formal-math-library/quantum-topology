/-
Bordisms realised as smooth domains of Euclidean space with its standard orientation.
-/
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.SmoothDomain
import Canon.Manifold.Orientation.Euclidean

/-!
# Bordisms that are smooth domains of Euclidean space

A bordism of dimension `m + 1` may be realised as a closed domain of `ℝ^(m + 1)`, by a map
`ι` which is injective and smooth and detects the smoothness of maps into the bordism
(`Manifold.IsSmoothDomain`) and which preserves orientation for the standard orientation of
`ℝ^(m + 1)`.  Such a realisation determines the bordism up to equivalence as soon as the image
and the parametrisation of the boundary are prescribed: the collars need not be.

## Main results

* `BordismB.exists_diffeomorph_of_isSmoothDomain_euclidean`: two bordisms realised in
  `ℝ^(m + 1)` with the same image are diffeomorphic, by an orientation-preserving diffeomorphism
  commuting with the realisations.
* `BordismB.Equiv.of_isSmoothDomain_euclidean`: if moreover the realisations agree on the
  boundary, at the points `inCollar (0, x)` and `outCollar (0, y)`, the bordisms are equivalent.
* `BordismB.isEmbedding_of_isSmoothDomain`: a realisation is a topological embedding.
* `BordismB.connectedSpace_of_isSmoothDomain`: the bordism is connected when its image is.
* `BordismB.Equiv.connectedSpace`: a bordism equivalent to a connected bordism is connected.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- Two bordisms realised as smooth domains of `ℝ^(m + 1)`, by orientation-preserving maps with
the same image, are diffeomorphic, by an orientation-preserving diffeomorphism which commutes
with the two realisations.  The ends of the two bordisms need not be the same. -/
theorem exists_diffeomorph_of_isSmoothDomain_euclidean {W : BordismB M N} {W' : BordismB M' N'}
    {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    {ι' : W'.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (h : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι) (h' : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι')
    (ho : W.orientation.Preserves (Manifold.Orientation.euclidean (m + 1)) ι)
    (ho' : W'.orientation.Preserves (Manifold.Orientation.euclidean (m + 1)) ι')
    (hrange : range ι = range ι') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ ∀ x, ι' (ψ x) = ι x := by
  have hmem : ∀ x, ∃ y, ι' y = ι x := fun x => by
    have : ι x ∈ range ι' := hrange ▸ mem_range_self x
    exact this
  have hmem' : ∀ y, ∃ x, ι x = ι' y := fun y => by
    have : ι' y ∈ range ι := hrange ▸ mem_range_self y
    exact this
  choose ψ hψ using hmem
  choose φ hφ using hmem'
  have hleft : ∀ x, φ (ψ x) = x := fun x => h.injective ((hφ _).trans (hψ x))
  have hright : ∀ y, ψ (φ y) = y := fun y => h'.injective ((hψ _).trans (hφ y))
  have hψs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ ψ :=
    h.contMDiff_of_ambient h' (F := id) contDiff_id hψ
  have hφs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ φ :=
    h'.contMDiff_of_ambient h (F := id) contDiff_id hφ
  refine ⟨⟨⟨ψ, φ, hleft, hright⟩, hψs, hφs⟩, fun x => ?_, hψ⟩
  exact Manifold.IsSmoothDomain.preservesAt_of_ambient _ (F := id) hψ (ho x) (ho' (ψ x))
    (PlaneDiffeo.IsOrientedDiffeo.refl.det_pos (ι x)) differentiableAt_id
    (h.contMDiff.mdifferentiable (by simp) _) (h'.contMDiff.mdifferentiable (by simp) _)
    (hψs.mdifferentiable (by simp) _)

variable {W W' : BordismB M N}

/-- Two bordisms realised as smooth domains of `ℝ^(m + 1)`, by orientation-preserving maps with
the same image which agree on the boundary, at the points `inCollar (0, x)` and
`outCollar (0, y)`, are equivalent: the collars need not agree. -/
theorem Equiv.of_isSmoothDomain_euclidean {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    {ι' : W'.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (h : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι) (h' : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι')
    (ho : W.orientation.Preserves (Manifold.Orientation.euclidean (m + 1)) ι)
    (ho' : W'.orientation.Preserves (Manifold.Orientation.euclidean (m + 1)) ι')
    (hrange : range ι = range ι')
    (hin : ∀ x : M.carrier, ι (W.inCollar (Manifold.halfLineMk 0, x)) =
      ι' (W'.inCollar (Manifold.halfLineMk 0, x)))
    (hout : ∀ y : N.carrier, ι (W.outCollar (Manifold.halfLineMk 0, y)) =
      ι' (W'.outCollar (Manifold.halfLineMk 0, y))) : W.Equiv W' := by
  obtain ⟨ψ, hψ, hψι⟩ := exists_diffeomorph_of_isSmoothDomain_euclidean h h' ho ho' hrange
  exact equiv_of_boundary ψ hψ (fun x => h'.injective ((hψι _).trans (hin x)))
    fun y => h'.injective ((hψι _).trans (hout y))

/-- A realisation of a bordism as a smooth domain of a normed space is a topological
embedding: the bordism is compact. -/
theorem isEmbedding_of_isSmoothDomain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : W.carrier → V} (h : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι) : Topology.IsEmbedding ι :=
  (h.contMDiff.continuous.isClosedEmbedding h.injective).isEmbedding

/-- A bordism realised as a smooth domain of a normed space is connected as soon as its image
is. -/
theorem connectedSpace_of_isSmoothDomain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : W.carrier → V} (h : Manifold.IsSmoothDomain (𝓡∂ (m + 1)) ι)
    (hc : IsConnected (range ι)) : ConnectedSpace W.carrier := by
  have hpre : IsPreconnected (univ : Set W.carrier) := by
    rw [← (isEmbedding_of_isSmoothDomain h).isInducing.isPreconnected_image, image_univ]
    exact hc.isPreconnected
  have : PreconnectedSpace W.carrier := ⟨hpre⟩
  obtain ⟨_, x, -⟩ := hc.nonempty
  exact ⟨⟨x⟩⟩

/-- A bordism equivalent to a connected bordism is connected. -/
theorem Equiv.connectedSpace (h : W.Equiv W') [ConnectedSpace W.carrier] :
    ConnectedSpace W'.carrier := by
  obtain ⟨ψ, -⟩ := h
  exact ψ.surjective.connectedSpace ψ.continuous

end BordismB
