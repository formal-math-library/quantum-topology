/-
Labels of all moves of a sphere with holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.NodeLabels

/-!
# Labels of the moves in genus zero

In a sphere with holes no pair of pants lies on both sides of a curve, so there are no S-moves.
Hence flat labels are the differences of a function along all moves if they are so along the
fusions, the braiding moves which keep the outer circle of a node and the twists of the holes.

## Main results

* `AdditionalLemmas.Lego.not_isSMove`: no S-moves.
* `AdditionalLemmas.Lego.IsFlat.isDifference_of_adj`: labels of all moves.
-/

open scoped Manifold ContDiff
open Set Metric Surface Surface.Planar Surface.PantsModel
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.PantsParity
open BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {X : ESurface (𝓡∂ 2) S} {k n : ℕ} {Φ : ℂ → S}
  {M N : Marking X} {φ : ℂ → S}

/-- The charts of the pairs of pants of a planar surface are injective on the closed pair of pants.
-/
theorem injOn_of_isStandardChart (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hM : M.IsStandard)
    (hφ : M.IsStandardChart φ) : InjOn φ (holedDisc 2 pantsHoles) := by
  obtain ⟨g, t, hg, ht, hT⟩ := exists_isTreeMarking_comp hΦ hk hM
  have hΨ := hΦ.comp_modelHomeo hg
  obtain ⟨x, hx, hxφ⟩ := exists_node hΨ hk ht hT hφ.1.2.2.1
  have hπ := isInnerModel_node hΨ hk ht hx hT.curves_eq hT.points_eq
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl hπ.isAdapted) hM
  obtain ⟨ψ, hψ, he⟩ := exists_standardChart_lift hπ (hRM.symm ▸ hφ) hxφ.ge
  obtain ⟨Q, -, hQ⟩ := exists_isSymmetry (isPantsChart_of_isStandardChart hψ).1
  intro z hz w hw e
  rw [← he hz, ← he hw] at e
  obtain ⟨hxp, hxq, -⟩ := mem_pieces hx
  have hm : ∀ p : Pants, nodeMap k x.1 x.2.1 x.2.2 p ∈ modelDisc k := fun p =>
    nodeClosure_subset_modelDisc ht hx ((image_nodeMap_closed hxp hxq).subset
      (mem_image_of_mem _ (mem_carrier_iff.1 p.2)))
  have h1 := Subtype.ext ((nodeMap k x.1 x.2.1 x.2.2).injective (hΨ.injOn (hm _) (hm _) e))
  rw [hQ z hz, hQ w hw] at h1
  exact injOn_lift (mem_carrier_iff.2 hz) (mem_carrier_iff.2 hw) (Q.injective h1)

/-- **There are no S-moves** in genus zero. -/
theorem not_isSMove (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hM : M.IsStandard) : ¬ M.IsSMove N := by
  rintro ⟨c, -, φ, hφ, hc, -⟩
  have h0 : leftPoint ∈ sphere (-1 : ℂ) (1 / 2) :=
    mem_sphere_iff_norm.2 (by simp [leftPoint, sub_add_eq_add_sub])
  obtain ⟨z, hz, he⟩ : φ leftPoint ∈ φ '' holeCircle 1 := by
    rw [hc 1 (by simp [pantsHoles]), ← hc (-1) (by simp [pantsHoles])]
    exact mem_image_of_mem φ h0
  have e := injOn_of_isStandardChart hΦ hk hM hφ (mem_pants_iff.2 (.inr ⟨_, right_mem_circles, hz⟩))
    (mem_pants_iff.2 (.inr ⟨_, left_mem_circles, h0⟩)) he
  have h1 := mem_sphere_iff_norm.1 (e ▸ hz : leftPoint ∈ sphere (1 : ℂ) (1 / 2))
  have h2 := (Complex.abs_re_le_norm (leftPoint - 1)).trans_eq h1
  norm_num [leftPoint] at h2

variable {Γ : Type*} [Group Γ] {θ : StandardMarkingClass X → StandardMarkingClass X → Γ}
  {f : StandardMarkingClass X → Γ}

/-- **Labels of all moves.**  In genus zero, flat labels are the differences of a function along all
moves if they are so along the fusions, the braiding moves which keep the outer circle of a node of
a bracketing and the twists of the holes. -/
theorem IsFlat.isDifference_of_adj (hθ : IsFlat θ) (hS : IsOfType S 0 (n + 1) 0)
    (hΦ : IsParam X k Φ) (hk : 2 ≤ k) (hf : IsNodePotential k Φ θ f)
    (hA : ∀ M N : StandardMarking X, M.1.IsFusionMove N.1 → IsDifference θ f (cls M) (cls N))
    {a b : StandardMarkingClass X} (h : (Surface.legoGraph X).Adj a b) : IsDifference θ f a b := by
  have key : ∀ (l : MoveKind) (M N : StandardMarking X), l.Rel M.1 N.1 →
      IsDifference θ f (cls M) (cls N) := fun l M N h => by
    cases l with
    | twist => exact hθ.isDifference_of_nodes hS hΦ hk hf (.inr h)
    | braiding => exact hθ.isDifference_of_nodes hS hΦ hk hf (.inl h)
    | fusion => exact hA M N h
    | sMove => exact (not_isSMove hΦ hk M.2 h).elim
  obtain ⟨l, M, N, hM, hN, hl⟩ := exists_leads_of_adj h
  rw [← (Subtype.ext hM : cls ⟨M, isStandard_of_toClass_eq hM⟩ = a),
    ← (Subtype.ext hN : cls ⟨N, isStandard_of_toClass_eq hN⟩ = b)]
  cases l with
  | fwd l => exact key l _ _ hl
  | bwd l => exact hθ.isDifference_symm (key l _ _ hl)

end AdditionalLemmas.Lego
