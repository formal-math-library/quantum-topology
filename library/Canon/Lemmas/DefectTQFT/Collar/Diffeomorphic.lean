/-
Decorated cobordisms which are diffeomorphic compatibly with the parametrised ends.
-/
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DefectTQFT.Collar.Straighten

/-!
# Diffeomorphisms compatible with the ends only

`DGGPR.DecoratedCobordism.IsDiffeomorphic` asks for a diffeomorphism which respects the collars.
Here it is shown that it is enough to respect the parametrisations of the two ends: the collars of
either cobordism are then straightened without moving the graph.  So neither the choice of
collars nor the way in which an isomorphism of surfaces is extended near the boundary matters.

## Main results

* `DefectTQFT.isDiffeomorphic_of_ends`: the criterion.
* `DefectTQFT.isDiffeomorphic_relabelOut_of_ends`: a diffeomorphism over an isomorphism of the
  outgoing surfaces.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
open BordismB DGGPR CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T U : DecoratedSurface C}

/-- The image of a graph which is straight in a collar contains the straight ribbons of the image
collar. -/
theorem ribbonsOver_map_subset {W W' : BordismB S.surface T.surface}
    (G : CobordismGraph (S := S) (S' := T) W) {F : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool} {P : Set (MarkedPoint C F)}
    {ε : ℝ} (hS : G.IsStraightBelow c top P ε)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (j : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) :
    ribbonsOver (collarLine (j ∘ c) top) P {v | -outward top * v ∈ Ioo 0 ε} ⊆
      (G.figure.map j).1 := by
  have hjc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (j ∘ c) := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier (hc q) (j.isLocalDiffeomorph _)
  have h := image_ribbonsOver (Ψ := collarLine c top) (Ψ' := collarLine (j ∘ c) top) (j := j)
    (f := id) (P := P) (I := {v | -outward top * v ∈ Ioo 0 ε})
    (fun p _ v _ => j.mdifferentiable (by simp) _)
    (fun v hv x => mdifferentiableAt_collarLine hc hv.1 x)
    (fun v hv x => mdifferentiableAt_collarLine hjc hv.1 x)
    (fun v _ => ⟨1, one_pos, hasDerivAt_id v⟩) (isOpen_Ioo.preimage (by fun_prop))
    (fun v _ x => rfl)
  rw [image_id, ← hS.2.1] at h
  exact h.ge.trans (image_mono (sep_subset _ _))

/-- **Decorated cobordisms are diffeomorphic as soon as an orientation-preserving diffeomorphism
respects the parametrised ends, carries graph to graph and the weights agree.** -/
theorem isDiffeomorphic_of_ends {M M' : DecoratedCobordism S T}
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∀ x, ψ (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x)
    (hout : ∀ x, ψ (M.toBordismB.outEnd x) = M'.toBordismB.outEnd x)
    (hfig : M.graph.figure.map ψ = M'.graph.figure) (hw : M.weight = M'.weight) :
    M.IsDiffeomorphic M' := by
  obtain ⟨W, G, n⟩ := M
  obtain ⟨W', G', n'⟩ := M'
  -- straighten the incoming collar
  obtain ⟨ε₁, hε₁, hS₁⟩ := G.exists_isStraightBelow_inCollar
  obtain ⟨ε₁', hε₁', hS₁'⟩ := G'.exists_isStraightBelow_inCollar
  obtain ⟨Φ₁, δ₁, hδ₁, hΦ₁, hΦ₁fix, hΦ₁or, hΦ₁fig⟩ := exists_diffeomorph_straighten G'
    (c := W'.inCollar) (c' := ψ ∘ W.inCollar) S.finite_marks S.injOn_pt hε₁' hε₁ hS₁'
    W'.isLocalDiffeomorph_inCollar W'.injective_inCollar
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier
      (W.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_inCollar) hin
    (hfig ▸ ribbonsOver_map_subset G hS₁ W.isLocalDiffeomorph_inCollar ψ)
  -- then the outgoing one, which has not moved along the end
  have hfig₁ : G.figure.map (ψ.trans Φ₁) = G'.figure := by
    have hfig' : G.figure.map ψ = G'.figure := hfig
    rw [Diffeomorph.coe_trans, ← BordismFigure.map_map_of_mem ψ Φ₁ _
      (fun z _ => ψ.mdifferentiable (by simp) _) (fun z _ => Φ₁.mdifferentiable (by simp) _),
      hfig', hΦ₁fig]
  have hout₁ : ∀ y, (ψ.trans Φ₁) (W.outCollar (halfLineMk 0, y)) =
      W'.outCollar (halfLineMk 0, y) := by
    intro y
    show Φ₁ (ψ (W.outEnd y)) = W'.outEnd y
    rw [hout y]
    exact hΦ₁fix _ fun ⟨p, _, hp⟩ => W'.inCollar_ne_outCollar p _ hp
  obtain ⟨ε₂, hε₂, hS₂⟩ := G.exists_isStraightBelow_outCollar
  obtain ⟨ε₂', hε₂', hS₂'⟩ := G'.exists_isStraightBelow_outCollar
  obtain ⟨Φ₂, δ₂, hδ₂, hΦ₂, hΦ₂fix, hΦ₂or, hΦ₂fig⟩ := exists_diffeomorph_straighten G'
    (c := W'.outCollar) (c' := (ψ.trans Φ₁) ∘ W.outCollar) T.finite_marks T.injOn_pt hε₂' hε₂
    hS₂' W'.isLocalDiffeomorph_outCollar W'.injective_outCollar
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W'.carrier
      (W.isLocalDiffeomorph_outCollar p) ((ψ.trans Φ₁).isLocalDiffeomorph _))
    ((ψ.trans Φ₁).injective.comp W.injective_outCollar) hout₁
    (hfig₁ ▸ ribbonsOver_map_subset G hS₂ W.isLocalDiffeomorph_outCollar (ψ.trans Φ₁))
  refine ⟨(ψ.trans Φ₁).trans Φ₂, ⟨?_, ⟨δ₁, hδ₁, fun p hp => ?_⟩, ⟨δ₂, hδ₂, fun p hp => ?_⟩⟩,
    ?_, hw⟩
  · exact (hψ.diffeomorph_trans (hΦ₁or _ _ W'.preserves_inCollar)).diffeomorph_trans
      (hΦ₂or _ _ (Manifold.Orientation.neg_preserves_iff.2 W'.reverses_outCollar))
  · show Φ₂ (Φ₁ (ψ (W.inCollar p))) = W'.inCollar p
    rw [show Φ₁ (ψ (W.inCollar p)) = W'.inCollar p from hΦ₁ p hp]
    exact hΦ₂fix _ fun ⟨q, _, hq⟩ => W'.inCollar_ne_outCollar p q hq.symm
  · exact hΦ₂ p hp
  · show G.figure.map ((ψ.trans Φ₁).trans Φ₂) = G'.figure
    rw [Diffeomorph.coe_trans (ψ.trans Φ₁) Φ₂, ← BordismFigure.map_map_of_mem (ψ.trans Φ₁) Φ₂ _
      (fun z _ => (ψ.trans Φ₁).mdifferentiable (by simp) _)
      (fun z _ => Φ₂.mdifferentiable (by simp) _), hfig₁, hΦ₂fig]

/-- A diffeomorphism of cobordisms over an isomorphism of their outgoing surfaces identifies the
second with the first with that end read through the isomorphism. -/
theorem isDiffeomorphic_relabelOut_of_ends {M : DecoratedCobordism S T}
    {M' : DecoratedCobordism S U} (g : SurfaceIso T U)
    (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
    (hψ : M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ)
    (hin : ∀ x, ψ (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x)
    (hout : ∀ x, ψ (M.toBordismB.outEnd x) = M'.toBordismB.outEnd (g.toDiffeomorph x))
    (hfig : M.graph.figure.map ψ = M'.graph.figure) (hw : M.weight = M'.weight) :
    (M.relabelOut g).IsDiffeomorphic M' := by
  refine isDiffeomorphic_of_ends (M := M.relabelOut g) ψ hψ hin (fun y => ?_) hfig hw
  show ψ (M.toBordismB.outEnd (g.toDiffeomorph.symm y)) = _
  rw [hout, g.toDiffeomorph.apply_symm_apply]

end DefectTQFT

end
