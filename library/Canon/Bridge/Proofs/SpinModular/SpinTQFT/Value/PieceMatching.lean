/-
Two covers of a closed linked bordism by pieces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph

/-!
# Matching the pieces of a closed linked bordism

Two covers of a linked bordism by pieces correspond piece by piece, by diffeomorphisms that carry
the links, and a diffeomorphism of bordisms that carries the link carries pieces to pieces.

## Main results

* `Canon.LinkedBordism.ClosedPieces.exists_matching`
* `Canon.LinkedBordism.ClosedPieces.pushforward`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.LinkedBordism.ClosedPieces

variable {S T S' T' : ExtendedSurface} {W : LinkedBordism S T}

/-- The differential of an injective local diffeomorphism separates vectors. -/
theorem injective_tangentMap_of_injective {E H E' H' A B : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B] {f : A → B}
    (hd : IsLocalDiffeomorph I J ∞ f) (hf : Injective f) : Injective (tangentMap I J f) := by
  rintro ⟨z, u⟩ ⟨z', u'⟩ e
  obtain rfl : z = z' := hf (congrArg Bundle.TotalSpace.proj e)
  exact congrArg _ ((bijective_differential (hd z) (by simp)).injective
    (eq_of_heq (Bundle.TotalSpace.mk.inj e).2))

/-- The differential of the embedding of a piece separates vectors. -/
theorem injective_tangentMap (D : W.ClosedPieces) (l : Fin D.n) :
    Injective (tangentMap (𝓡 3) (collarModel 2) (D.map l)) :=
  injective_tangentMap_of_injective (D.isEmbedding l).2.2.1 (D.isEmbedding l).2.1

/-- **Two covers by pieces correspond piece by piece**, by diffeomorphisms over the bordism that
carry the links. -/
theorem exists_matching (D E : W.ClosedPieces) :
    ∃ e : Fin D.n ≃ Fin E.n, ∀ k,
      ∃ φ : (D.piece k).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (E.piece (e k)).carrier,
      IsOrientationPreserving (D.piece k).orientation (E.piece (e k)).orientation φ ∧
      (∀ q, tangentMap (𝓡 3) (collarModel 2) (D.map k) q =
        tangentMap (𝓡 3) (collarModel 2) (E.map (e k)) (tangentMap (𝓡 3) (𝓡 3) φ q)) ∧
      tangentMap (𝓡 3) (𝓡 3) φ '' (D.link k).support = (E.link (e k)).support := by
  have meet : ∀ k, ∃ l, range (D.map k) = range (E.map l) := fun k => by
    obtain ⟨z⟩ : Nonempty (D.piece k).carrier := inferInstance
    obtain ⟨l, q, hq⟩ := mem_iUnion.1 (E.cover.ge (mem_univ (D.map k z)))
    exact ⟨l, by rw [D.range_eq_connectedComponent z, E.range_eq_connectedComponent q, hq]⟩
  choose σ hσ using meet
  have hbij : Bijective σ := by
    refine ⟨fun k k' hk => ?_, fun l => ?_⟩
    · obtain ⟨z⟩ : Nonempty (D.piece k).carrier := inferInstance
      obtain ⟨z', hz'⟩ := (hσ k').symm.le (hk ▸ (hσ k).le (mem_range_self z))
      exact D.eq_of_map_eq hz'.symm
    · obtain ⟨q⟩ : Nonempty (E.piece l).carrier := inferInstance
      obtain ⟨k, z, hz⟩ := mem_iUnion.1 (D.cover.ge (mem_univ (E.map l q)))
      obtain ⟨w, hw⟩ := (hσ k).le ⟨z, hz⟩
      exact ⟨k, E.eq_of_map_eq hw⟩
  refine ⟨Equiv.ofBijective σ hbij, fun k => ?_⟩
  obtain ⟨-, hfi, hfd, hfo⟩ := D.isEmbedding k
  obtain ⟨-, hgi, hgd, hgo⟩ := E.isEmbedding (σ k)
  let Φ := hfd.toPartialDiffeomorphOfInjective hfi
  let Ψ := hgd.toPartialDiffeomorphOfInjective hgi
  have hmem : ∀ z, D.map k z ∈ range (E.map (σ k)) := fun z => (hσ k).le (mem_range_self z)
  have hmem' : ∀ q, E.map (σ k) q ∈ range (D.map k) := fun q => (hσ k).ge (mem_range_self q)
  let φ : (D.piece k).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (E.piece (σ k)).carrier :=
    { toFun := fun z => Ψ.invFun (D.map k z)
      invFun := fun q => Φ.invFun (E.map (σ k) q)
      left_inv := fun z => hfi ((invFun_eq (hmem' _)).trans (invFun_eq (hmem z)))
      right_inv := fun q => hgi ((invFun_eq (hmem _)).trans (invFun_eq (hmem' q)))
      contMDiff_toFun := Ψ.contMDiffOn_invFun.comp_contMDiff hfd.contMDiff hmem
      contMDiff_invFun := Φ.contMDiffOn_invFun.comp_contMDiff hgd.contMDiff hmem' }
  have hgφ : E.map (σ k) ∘ φ = D.map k := funext fun z => invFun_eq (hmem z)
  have hd : MDifferentiable (𝓡 3) (collarModel 2) (E.map (σ k)) := hgd.mdifferentiable (by simp)
  have hφd : MDifferentiable (𝓡 3) (𝓡 3) φ := φ.mdifferentiable (by simp)
  have hT : ∀ q, tangentMap (𝓡 3) (collarModel 2) (D.map k) q =
      tangentMap (𝓡 3) (collarModel 2) (E.map (σ k)) (tangentMap (𝓡 3) (𝓡 3) φ q) := fun q => by
    rw [← tangentMap_comp_at q (hd _) (hφd _), hgφ]
  have hsupp : tangentMap (𝓡 3) (𝓡 3) φ '' (D.link k).support = (E.link (σ k)).support := by
    rw [D.support_link, E.support_link]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact show _ ∈ W.link.support from hT q ▸ hq
    · have e : tangentMap (𝓡 3) (𝓡 3) φ (tangentMap (𝓡 3) (𝓡 3) φ.symm q) = q := by
        rw [← tangentMap_comp_at q (hφd _) (φ.symm.mdifferentiable (by simp) _),
          show φ ∘ φ.symm = id from funext φ.apply_symm_apply, tangentMap_id, id_eq]
      refine ⟨tangentMap (𝓡 3) (𝓡 3) φ.symm q, ?_, e⟩
      show _ ∈ W.link.support
      rw [hT, e]
      exact hq
  exact ⟨φ, fun z => PreservesOrientationAt.of_comp_left (hgo (φ z)) (hgφ.symm ▸ hfo z) (hd _)
    (hφd z), hT, hsupp⟩

/-- The images of pieces under a diffeomorphism that carries the link. -/
def pushforward (D : W.ClosedPieces) {W' : LinkedBordism S' T'}
    (φ : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W'.bordism.carrier)
    (hφ : IsOrientationPreserving W.bordism.orientation W'.bordism.orientation φ)
    (hs : tangentMap (collarModel 2) (collarModel 2) φ '' W.link.support = W'.link.support) :
    W'.ClosedPieces where
  n := D.n
  piece := D.piece
  map l := φ ∘ D.map l
  link := D.link
  isEmbedding l :=
    ⟨(D.isEmbedding l).1, φ.injective.comp (D.isEmbedding l).2.1,
      fun x => ((D.isEmbedding l).2.2.1 x).comp _ _ (φ.isLocalDiffeomorph _),
      hφ.comp (D.isEmbedding l).2.2.2 (φ.mdifferentiable (by simp))
        ((D.isEmbedding l).2.2.1.mdifferentiable (by simp))⟩
  disjoint i j hij := by
    show Disjoint (range _) (range _)
    rw [range_comp, range_comp]
    exact (disjoint_image_iff φ.injective).2 (D.disjoint hij)
  cover := by
    simp only [range_comp]
    rw [← image_iUnion, D.cover, image_univ]
    exact range_eq_univ.2 φ.surjective
  support_link l := by
    have hinj : Injective (tangentMap (collarModel 2) (collarModel 2) φ) := by
      refine LeftInverse.injective (g := tangentMap (collarModel 2) (collarModel 2) φ.symm)
        fun q => ?_
      rw [← tangentMap_comp_at q (φ.symm.mdifferentiable (by simp) _)
        (φ.mdifferentiable (by simp) _), show φ.symm ∘ φ = id from funext φ.symm_apply_apply,
        tangentMap_id, id_eq]
    rw [← hs, D.support_link l]
    ext q
    rw [mem_preimage, mem_preimage, tangentMap_comp_at q (φ.mdifferentiable (by simp) _)
      ((D.isEmbedding l).2.2.1.mdifferentiable (by simp) _), hinj.mem_set_image]

end Canon.LinkedBordism.ClosedPieces

end
