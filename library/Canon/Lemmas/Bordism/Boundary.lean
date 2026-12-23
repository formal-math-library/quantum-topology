/-
The boundary of a collared bordism is the disjoint union of its two ends.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.HalfLine

/-!
# The boundary of a bordism

For a collared bordism `W` from `M` to `N`, the feet of the two collars give a continuous
injective map `BordismB.boundaryMap W : M ⊕ N → W` whose image is the boundary of the manifold
`W`; since `M` and `N` are compact it is a homeomorphism onto the boundary,
`BordismB.boundaryHomeomorph W`.
-/
open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The incoming collar of a bordism is continuous. -/
theorem continuous_inCollar : Continuous W.inCollar :=
  W.isLocalDiffeomorph_inCollar.contMDiff.continuous

/-- The outgoing collar of a bordism is continuous. -/
theorem continuous_outCollar : Continuous W.outCollar :=
  W.isLocalDiffeomorph_outCollar.contMDiff.continuous

/-- A point of the half-line has coordinate zero exactly when it is the end point. -/
theorem halfLine_coord_eq_zero_iff (t : EuclideanHalfSpace 1) :
    t.1 0 = 0 ↔ t = Manifold.halfLineMk 0 := by
  constructor
  · intro h
    apply Manifold.halfLine_ext
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact h
  · rintro rfl
    exact Manifold.halfLineCoord_mk_of_nonneg le_rfl

/-- The map from the disjoint union of the two ends of a bordism to the bordism: a point of the
incoming end goes to the foot of the incoming collar over it, and likewise for the outgoing
end. -/
def boundaryMap (x : M.carrier ⊕ N.carrier) : W.carrier :=
  Sum.elim (fun x => W.inCollar (Manifold.halfLineMk 0, x))
    (fun y => W.outCollar (Manifold.halfLineMk 0, y)) x

/-- The boundary map of a bordism is continuous. -/
theorem continuous_boundaryMap : Continuous W.boundaryMap :=
  continuous_sum_dom.2 ⟨W.continuous_inCollar.comp (by fun_prop),
    W.continuous_outCollar.comp (by fun_prop)⟩

/-- The boundary map of a bordism is injective. -/
theorem injective_boundaryMap : Injective W.boundaryMap := by
  rintro (x | x) (y | y) h
  · have := W.injective_inCollar h
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]
  · exact absurd h (fun h => (Set.disjoint_left.1 W.disjoint_range) ⟨_, h⟩ ⟨_, rfl⟩)
  · exact absurd h (fun h => (Set.disjoint_left.1 W.disjoint_range) ⟨_, h.symm⟩ ⟨_, rfl⟩)
  · have := W.injective_outCollar h
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

/-- The image of the boundary map of a bordism is the boundary of the underlying manifold. -/
theorem range_boundaryMap : range W.boundaryMap = (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq]
  ext w
  simp only [boundaryMap, mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, mem_union, mem_image,
    Prod.exists, mem_ofPred_eq, halfLine_coord_eq_zero_iff]
  constructor
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact Or.inl ⟨_, x, rfl, rfl⟩
    · exact Or.inr ⟨_, y, rfl, rfl⟩
  · rintro (⟨t, x, rfl, rfl⟩ | ⟨t, y, rfl, rfl⟩)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

/-- **The boundary of a bordism.** The boundary of a bordism from `M` to `N` is homeomorphic to
the disjoint union of `M` and `N`, by the feet of the two collars. -/
def boundaryHomeomorph : M.carrier ⊕ N.carrier ≃ₜ (𝓡∂ (m + 1)).boundary W.carrier :=
  (W.continuous_boundaryMap.isClosedEmbedding W.injective_boundaryMap).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr W.range_boundaryMap)

/-- The boundary homeomorphism sends a point to the foot of the collar over it. -/
theorem coe_boundaryHomeomorph (x : M.carrier ⊕ N.carrier) :
    (W.boundaryHomeomorph x : W.carrier) = W.boundaryMap x :=
  rfl

end BordismB
