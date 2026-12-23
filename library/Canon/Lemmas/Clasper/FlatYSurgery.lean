/-
Surgery on a Y-clasper whose leaves are unknotted and unlinked gives the manifold back.
-/
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.ModelEmbedding
import Canon.Lemmas.Clasper.EdgeTree

/-!
# Surgery on a Y-clasper with trivial leaves

The flat Y-clasper `Clasper.flatY` has one node and three leaves, each of which bounds a disc
that meets nothing else.  Its framed link has six components, the solid tori
`Clasper.slotTube`: at each slot of the node a component at the node and a component around the
leaf, clasped once; the three components at the node form Borromean rings.  Surgery on each
clasped pair is realised by a map which moves only points near the component at the node and
near the disc of the leaf, and the three regions are disjoint (`Clasper.exists_slotSurgery`).
So the surgery is realised inside the model space by a map with compact support, and it gives
back every oriented 3-manifold in which the clasper is placed by an orientation-preserving
embedding of the model space.

## Main results

* `Clasper.isSurgeryTube_flatY_slotTube`: the six solid tori `Clasper.slotTube` are a system of
  solid tori of the flat Y-clasper.
* `Clasper.exists_isTubeExchange_slotTube`: the surgery along them is realised inside the model
  space by a map which is the identity outside a compact set.
* `Clasper.isSurgeryResult_map_flatY`: the image of the flat Y-clasper in an oriented 3-manifold
  has the manifold itself as a surgery result.
* `Clasper.isSurgeryResult_sphereY`: surgery on the Y-clasper of the 3-sphere gives the 3-sphere.
* `Clasper.isYSurgery_one_self`: every non-empty closed oriented 3-manifold is obtained from
  itself by a `Y_1`-surgery.
-/

open scoped Manifold ContDiff

namespace Clasper

/-- The six solid tori `Clasper.slotTube` are a system of solid tori around the framed link of
the flat Y-clasper: `slotTube (k, false)` is the component at the slot `k` of the node and
`slotTube (k, true)` the component around the `k`-th leaf. -/
theorem isSurgeryTube_flatY_slotTube {γ : Set (ℝ × ℂ)}
    {hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ}
    {hn : ∀ p ∈ nodeDomain, p ∉ γ} :
    (flatY γ hl hn).IsSurgeryTube (⋃ c, flatYChart c '' chartDomain c) slotTube := by
  refine isSurgeryTube_flatY slotTube ?_
  rintro (k | d | ⟨v, k⟩) t w hw
  · show slotRot k (stdFlip false (stdTube (t, w))) =
      slotRot k (stdFlip false (slotRot 0 (stdTube (t, w))))
    rw [slotRot_zero]
  · exact d.elim0
  · rfl

/-- The surgery along the six solid tori of the flat Y-clasper is realised inside the model
space, with the new solid tori `Clasper.slotNu`, by a map which is the identity outside a
compact set. -/
theorem exists_isTubeExchange_slotTube :
    ∃ (f : ℝ × ℂ → ℝ × ℂ) (K : Set (ℝ × ℂ)), IsCompact K ∧ (∀ p, p ∉ K → f p = p) ∧
      IsTubeExchange stdOr slotTube slotNu f := by
  obtain ⟨f, -, hout, h⟩ := exists_slotSurgery
  exact ⟨f, _, isCompact_iUnion_slotRot_claspSupport,
    fun p hp => hout p fun k hk => hp (Set.mem_iUnion.2 ⟨k, hk⟩), isTubeRegluing_of_t2 h⟩

section Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **Surgery on a Y-clasper with unknotted, unlinked leaves gives the manifold back.**  The
image of the flat Y-clasper under a smooth injective map `j` of the model space into an oriented
3-manifold `(M, oM)` which preserves orientation has `(M, oM)` itself as a surgery result: each
of the three leaves bounds a disc in the image of `j` which meets nothing else, and the surgery
along the six solid tori of the clasper is realised by a map of `M` which moves only points of
the image of a compact set. -/
theorem isSurgeryResult_map_flatY {γ₀ : Set (ℝ × ℂ)}
    {hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ₀}
    {hn : ∀ p ∈ nodeDomain, p ∉ γ₀} {γ : Set M} {j : ℝ × ℂ → M}
    (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (hor : stdOr.Preserves oM j) (hint : ∀ x, j x ∈ (𝓡 3).interior M)
    (hγ : ∀ x, j x ∈ γ ↔ x ∈ γ₀) :
    ((flatY γ₀ hl hn).map oM γ j hj hinj hor hint hγ).IsSurgeryResult oM := by
  obtain ⟨f, K, hK, hfK, hf⟩ := exists_isTubeExchange_slotTube
  exact isSurgeryTube_flatY_slotTube.isSurgeryResult_map_of_isTubeExchange hf hK hfK hj hinj hor
    hint hγ

end Manifold

/-- **Surgery on the Y-clasper of the 3-sphere gives the 3-sphere back.** -/
theorem isSurgeryResult_sphereY : sphereY.IsSurgeryResult (Manifold.sphereOrientation 3) :=
  isSurgeryResult_map_flatY _ _ _ _ _

/-- Every non-empty closed oriented 3-manifold is obtained from itself by a `Y_1`-surgery: the
surgery on a Y-clasper in a coordinate ball whose three leaves are unknotted and unlinked. -/
theorem isYSurgery_one_self (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    IsYSurgery 1 M M := by
  obtain ⟨j, hj, hinj, hor, -⟩ :=
    exists_modelEmbedding M.orientation (Classical.arbitrary M.carrier)
  have hint : ∀ x, j x ∈ (𝓡 3).interior M.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hcon : IsConnected ((flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map M.orientation
      (∅ : Set M.carrier) j hj hinj hor hint (fun _ => Iff.rfl)).carrier := by
    rw [GraphClasper.carrier_map]
    exact isConnected_flatY_carrier.image _ hj.continuous.continuousOn
  exact ⟨_, hcon, (GraphClasper.isAllowable_iff_of_isConnected hcon).2 ⟨rfl, Nat.one_pos⟩, rfl,
    isSurgeryResult_map_flatY hj hinj hor hint fun _ => Iff.rfl⟩

end Clasper
