/-
Surgeries along claspers do not depend on the smooth structure of a cobordism.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transfer.CommonPiece
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Domain

/-!
# Claspers and the smooth structure of a cobordism

A cobordism is a topological manifold, and a clasper in it is smooth for a structure on an open part
of the interior, a `FiniteTypeFoundations.Cobordism.InteriorPiece`.  A smooth cobordism has one such
structure on its whole interior.  Here every cobordism has one, and its surgeries are those along
the claspers which are smooth for it.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_interiorPiece_range_eq`: the interior has a smooth
  structure.
* `FiniteTypeFoundations.Cobordism.isYkSurgery_iff_of_range_eq`: any one gives all surgeries.
-/

open Set Topology TopManifold TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g f k : ℕ} {M N : Cobordism g f}

/-- **The interior of a cobordism has a smooth structure**, as a piece. -/
theorem exists_interiorPiece_range_eq (M : Cobordism g f) :
    ∃ R : M.InteriorPiece, range R.map = manifoldInterior 3 M.carrier := by
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := hM.secondCountableTopology
  let W : Opens M.carrier := ⟨manifoldInterior 3 M.carrier, hM.isOpen_manifoldInterior⟩
  obtain ⟨X, _, _, _, cs, hX, D, -, -, ⟨e⟩⟩ := Manifold3.exists_smoothDomain hM
  let i : W → X := fun w => e.symm w
  have hi : Continuous i := by fun_prop
  have hinj : Function.Injective i := fun a b h =>
    Subtype.ext (e.symm.injective (Subtype.ext h))
  have hW : ∀ w : W, ∃ φ : OpenPartialHomeomorph W Space, w ∈ φ.source := fun w => by
    obtain ⟨φ, hφ⟩ := (hM.2.2 (w : M.carrier)).resolve_right fun ⟨_, hb⟩ => w.2 hb
    exact ⟨(W.openPartialHomeomorphSubtypeCoe ⟨w⟩).trans φ, by simpa using hφ⟩
  have hio : IsOpenEmbedding i := .of_continuous_injective_isOpenMap hi hinj
    (isOpenMap_of_injective_of_euclidean_charts hW
      (fun y => ⟨chartAt Space y, mem_chart_source Space y⟩) hi hinj)
  let O : Opens X := ⟨range i, hio.isOpen_range⟩
  let q : O ≃ₜ W := hio.isEmbedding.toHomeomorph.symm
  let cW : ChartedSpace Space W := q.isLocalHomeomorph.chartedSpace q.surjective
  have hW' : IsManifold (𝓡 3) ∞ W := Manifold.isManifold_chartedSpace q.isLocalHomeomorph
    q.surjective (Manifold.hasContMDiffTransitions_of_injective q.injective)
  obtain ⟨oW, hoW⟩ := exists_isOrientedPiece_subtype (o := M.orientation) hM W Subset.rfl
  exact ⟨⟨{ carrier := W, orientation := oW }, Subtype.val, hoW⟩, Subtype.range_coe⟩

/-- **Surgeries along claspers do not depend on the smooth structure**: for any smooth structure `R`
on the interior of the cobordism `M`, the `Y_k`-surgeries of `M` are the surgeries along the
connected claspers with `k` nodes which are smooth for `R`. -/
theorem isYkSurgery_iff_of_range_eq {R : M.InteriorPiece}
    (hR : range R.map = manifoldInterior 3 M.carrier) :
    M.IsYkSurgery k N ↔ ∃ G : GraphClasper R.space.orientation (∅ : Set R.space.carrier),
      IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = k ∧
        ∃ (U : Set R.space.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → R.space.carrier),
          G.IsSurgeryTube U κ ∧ M.IsSurgeryAlong R κ N := by
  refine ⟨fun ⟨P, G, hc, ha, hk, U, κ, hκ, hs⟩ => ?_, fun h => ⟨R, h⟩⟩
  have := M.isTopologicalManifold.t2Space
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  choose j hj using fun x => hR.symm.subset (P.map_mem_interior x)
  have hje : IsOpenEmbedding j := .of_comp _ R.isOrientedPiece.1
    ((funext hj : R.map ∘ j = P.map) ▸ P.isOrientedPiece.1)
  let W : Opens R.space.carrier := ⟨range j, hje.isOpen_range⟩
  let F : P.space.carrier ≃ₜ W := hje.isEmbedding.toHomeomorph
  obtain ⟨T, K, hK, hTK, hreg⟩ := exists_regular_on_compact F G.isCompact_carrier
  obtain ⟨Φ, hΦ, -, hΦm⟩ := P.exists_homeomorph_extend T hK hTK
  let O : Opens P.space.carrier := ⟨Canon.Smoothing.regularSet (T.trans F),
    Canon.Smoothing.isOpen_regularSet _⟩
  obtain ⟨U₀, κ₀, hκ₀, hU₀⟩ := hκ.exists_isSurgeryTube_subset O.isOpen hreg
  obtain ⟨G₁, hc₁, ha₁, hn₁, U₁, κ₁, hκ₁, hN₁⟩ := exists_clasper_of_localDiffeomorph
    (P := P.moved Φ hΦm) (R := R) O (fun x => ((T.trans F) x.1 : W))
    (fun x => ((O.isLocalDiffeomorph_val x).comp (K := 𝓡 3) (P := W) x.2).comp (K := 𝓡 3)
      (P := R.space.carrier) (W.isLocalDiffeomorph_val _))
    (fun x => (hj _).trans (hΦ x.1).symm) hc ha hκ₀ (hU₀.trans inter_subset_left)
  exact ⟨G₁, hc₁, ha₁, hn₁.trans hk, U₁, κ₁, hκ₁,
    hN₁ _ ((hs.of_isSurgeryTube hκ hκ₀).moved Φ hΦm)⟩

end FiniteTypeFoundations.Cobordism
