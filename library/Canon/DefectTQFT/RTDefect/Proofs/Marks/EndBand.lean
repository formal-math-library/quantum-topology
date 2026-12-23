/-
Bands of walls at the ends of a bordism.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Marks.EndMotion
import Canon.Lemmas.Manifold.HalfLineProd

/-!
# The bands over the circles of the two ends

Annuli on the two ends of a bordism give, along the collars, bands in the bordism: the products
of the annuli with the depth.

## Main definitions and results

* `FieldTheoryResults.RTDefect.endBand`: the bands of both ends together.
* `FieldTheoryResults.RTDefect.isOpenEmbedding_endBand`: they embed openly.
-/

open Set Filter Function Topology BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {M N : ClosedOrientedManifold 2} {ι ι' : Type*} (V : BordismB M N)
  (e : ι → Circle × ℝ → M.carrier) (e' : ι' → Circle × ℝ → N.carrier)

/-- The point of a band at given depth: the annulus seen along the collar of its end. -/
def endBand (q : EuclideanHalfSpace 1 × (((ι ⊕ ι') × Circle) × ℝ)) : V.carrier :=
  Sum.elim (fun a => V.inCollar (q.1, e a (q.2.1.2, q.2.2)))
    (fun a => V.outCollar (q.1, e' a (q.2.1.2, q.2.2))) q.2.1.1

variable {V e e'}

/-- A point of a band lies at its depth. -/
@[simp]
theorem endBand_mem_endZone (q : EuclideanHalfSpace 1 × (((ι ⊕ ι') × Circle) × ℝ)) {A : Set ℝ} :
    endBand V e e' q ∈ endZone V A ↔ Manifold.halfLineCoord q.1 ∈ A := by
  obtain ⟨u, ⟨i | i, z⟩, r⟩ := q <;> simp [endBand]

/-- The disjoint annuli of both ends give disjoint bands. -/
theorem injective_endBand (he : Injective fun p : ι × (Circle × ℝ) => e p.1 p.2)
    (he' : Injective fun p : ι' × (Circle × ℝ) => e' p.1 p.2) : Injective (endBand V e e') := by
  rintro ⟨u, ⟨i | i, z⟩, r⟩ ⟨v, ⟨j | j, w⟩, s⟩ h <;> simp only [endBand, Sum.elim_inl,
    Sum.elim_inr] at h
  · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (V.injective_inCollar h)
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (he (a₁ := (i, z, r)) (a₂ := (j, w, s)) h)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl
  · exact absurd (mem_range_self _) (disjoint_left.1 V.disjoint_range ⟨_, h⟩)
  · exact absurd (mem_range_self _) (disjoint_left.1 V.disjoint_range.symm ⟨_, h⟩)
  · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (V.injective_outCollar h)
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (he' (a₁ := (i, z, r)) (a₂ := (j, w, s)) h)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl

variable (he : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (e a))
  (he' : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (e' a))

include he he' in
/-- Each band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endBand (i : ι ⊕ ι') :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ))) (𝓡∂ (2 + 1)) ∞
      fun q : EuclideanHalfSpace 1 × (Circle × ℝ) => endBand V e e' (q.1, (i, q.2.1), q.2.2) := by
  rcases i with a | a <;> intro q
  · exact (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap
      (he a q.2)).comp (𝓡∂ (2 + 1)) V.carrier (V.isLocalDiffeomorph_inCollar _)
  · exact (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap
      (he' a q.2)).comp (𝓡∂ (2 + 1)) V.carrier (V.isLocalDiffeomorph_outCollar _)

variable [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace ι'] [DiscreteTopology ι']

include he he' in
/-- The bands of the ends embed openly. -/
theorem isOpenEmbedding_endBand (hei : Injective fun p : ι × (Circle × ℝ) => e p.1 p.2)
    (hei' : Injective fun p : ι' × (Circle × ℝ) => e' p.1 p.2) :
    IsOpenEmbedding (endBand V e e') := by
  let Φ : EuclideanHalfSpace 1 × (((ι ⊕ ι') × Circle) × ℝ) ≃ₜ
      (ι ⊕ ι') × (EuclideanHalfSpace 1 × (Circle × ℝ)) :=
    { toFun := fun q => (q.2.1.1, q.1, q.2.1.2, q.2.2)
      invFun := fun q => (q.2.1, (q.1, q.2.2.1), q.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : (ι ⊕ ι') × (EuclideanHalfSpace 1 × (Circle × ℝ)) → V.carrier := fun q =>
    endBand V e e' (q.2.1, (q.1, q.2.2.1), q.2.2.2)
  have hi := fun i => isLocalDiffeomorph_endBand (V := V) he he' i
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hi i).contMDiff.continuous)
      ((injective_endBand hei hei').comp Φ.symm.injective) ?_
    exact isOpenMap_prod_of_discrete_left.2 fun i => (hi i).isLocalHomeomorph.isOpenMap
  exact hg.comp Φ.isOpenEmbedding

/-- The half line above a positive depth is that interval. -/
theorem isOpenEmbedding_halfLineMk {a b : ℝ} (ha : 0 ≤ a) :
    IsOpenEmbedding fun u : Ioo a b => Manifold.halfLineMk u := by
  have hu : ∀ u : Ioo a b, Manifold.halfLineCoord (Manifold.halfLineMk u) = u := fun u =>
    Manifold.halfLineCoord_mk_of_nonneg (ha.trans u.2.1.le)
  refine ⟨IsEmbedding.of_comp (Manifold.continuous_halfLineMk.comp continuous_subtype_val)
    Manifold.continuous_halfLineCoord ?_, ?_⟩
  · rw [show Manifold.halfLineCoord ∘ (fun u : Ioo a b => Manifold.halfLineMk u) = Subtype.val from
      funext hu]
    exact IsEmbedding.subtypeVal
  · have : range (fun u : Ioo a b => Manifold.halfLineMk u) =
        Manifold.halfLineCoord ⁻¹' Ioo a b := by
      ext p
      exact ⟨by rintro ⟨u, rfl⟩; show _ ∈ Ioo a b; rw [hu]; exact u.2,
        fun hp => ⟨⟨_, hp⟩, Manifold.halfLineMk_coord p⟩⟩
    rw [this]
    exact isOpen_Ioo.preimage Manifold.continuous_halfLineCoord

end FieldTheoryResults.RTDefect

end
