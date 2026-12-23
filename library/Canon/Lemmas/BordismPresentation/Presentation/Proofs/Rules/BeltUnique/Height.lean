/-
The height of a handle of index one whose feet lie in distinct components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Visits
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces

/-!
# The height of a separating handle

When the feet of a handle of index one lie in distinct components of the incoming surface the
bordism has a height: a real function which is the coordinate along the solid cylinder and is
zero over the component of one foot and one over the others.  The middle disc is the level one
half, so it separates, and so does the belt in the outgoing surface.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.exists_height`: the height.
* `BordismPresentation.Handle.IsHandlePieces.range_belt`: the belt is its middle level.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology BordismB

noncomputable section

namespace BordismPresentation.Handle.IsHandlePieces

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h)
include H

/-- **The height.** -/
theorem exists_height (hd : d true 0 ∉ connectedComponent (d false 0)) :
    ∃ Φ : C(W.carrier, ℝ), (∀ q, Φ (h q) = q.1) ∧ ∀ w, Φ w = 1 / 2 → w ∈ middleDisc h := by
  classical
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  set Q := connectedComponent (d false 0)
  have hfoot : ∀ i v, d i v ∈ Q ↔ i = false := fun i v => by
    have hmem : ∀ j, d j v ∈ connectedComponent (d j 0) := fun j => (isPreconnected_range
      (H.disc.isLocalDiffeomorph j).contMDiff.continuous).subset_connectedComponent
        (mem_range_self 0) (mem_range_self v)
    refine ⟨fun hm => ?_, fun hi => hi ▸ hmem false⟩
    cases i
    · rfl
    · refine absurd ?_ hd
      rw [show Q = connectedComponent (d true v) from connectedComponent_eq hm,
        ← connectedComponent_eq (hmem true)]
      exact mem_connectedComponent
  let S : Bool → Set W.carrier := fun i => e '' ((if i then Qᶜ else Q) ×ˢ univ)
  have hS : ∀ i, IsClosed (S i) := fun i => by
    refine ((IsClosed.isCompact ?_).prod isCompact_univ |>.image H.cylinder.continuous).isClosed
    cases i
    · exact isClosed_connectedComponent
    · exact isOpen_connectedComponent.isClosed_compl
  let f : W.carrier → ℝ := fun w =>
    if hw : w ∈ range h then (hw.choose.1 : ℝ) else if w ∈ S false then 0 else 1
  have hfh : ∀ q, f (h q) = q.1 := fun q => by
    have hw : h q ∈ range h := mem_range_self q
    show dite _ _ _ = _
    rw [dif_pos hw, H.injective hw.choose_spec]
  have hfS : ∀ i, ∀ w ∈ S i, f w = (endPoint i : ℝ) := by
    rintro i _ ⟨p, ⟨hp, -⟩, rfl⟩
    by_cases hw : e p ∈ range h
    · obtain ⟨q, hq⟩ := hw
      obtain ⟨j, hj, hj'⟩ := H.exists_foot hq.symm
      rw [← hq, hfh, hj]
      subst hj'
      cases i <;> cases j <;> simp_all
    · show dite _ _ _ = _
      rw [dif_neg hw]
      cases i
      · rw [if_pos ⟨p, ⟨hp, mem_univ _⟩, rfl⟩]
        simp
      · rw [if_neg ?_]
        · simp
        rintro ⟨p', ⟨hp', -⟩, he⟩
        exact hp (H.cylinder.injective he ▸ hp')
  have hcover : range h ∪ S false ∪ S true = univ := eq_univ_of_forall fun w => by
    rcases (H.cover.symm ▸ mem_univ w : w ∈ range e ∪ range h) with ⟨p, rfl⟩ | hw
    · by_cases hp : p.1 ∈ Q
      · exact .inl (.inr ⟨p, ⟨hp, mem_univ _⟩, rfl⟩)
      · exact .inr ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
    · exact .inl (.inl hw)
  have hclosed : IsClosed (range h) := (isCompact_range H.continuous).isClosed
  have hf : Continuous f := by
    rw [← continuousOn_univ, ← hcover]
    refine ((ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr (hfS false)) hclosed
      (hS false)).union_of_isClosed (continuousOn_const.congr (hfS true))
      (hclosed.union (hS false)) (hS true))
    rw [← image_univ,
      (H.continuous.isClosedEmbedding H.injective).isInducing.continuousOn_image_iff,
      continuousOn_univ, show f ∘ h = fun q => (q.1 : ℝ) from funext hfh]
    fun_prop
  refine ⟨⟨f, hf⟩, hfh, fun w hw => ?_⟩
  rcases (hcover.symm ▸ mem_univ w : w ∈ range h ∪ S false ∪ S true) with (⟨q, rfl⟩ | hm) | hm
  · refine ⟨q.2, congrArg h (Prod.ext (Subtype.ext ?_) rfl)⟩
    exact ((hfh q).symm.trans hw).symm
  all_goals
    have := (hfS _ w hm).symm.trans hw
    norm_num at this

/-- **The belt is the middle level of the height.** -/
theorem range_belt {b : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (middle, Surgery.discBoundary u)) {Φ : C(W.carrier, ℝ)}
    (hΦ : ∀ q, Φ (h q) = q.1) (hΦm : ∀ w, Φ w = 1 / 2 → w ∈ middleDisc h) :
    range b = {y | Φ (W.outEnd y) = 1 / 2} := by
  refine Subset.antisymm (range_subset_iff.2 fun u => ?_) fun y hy => ?_
  · show Φ (W.outEnd (b u)) = 1 / 2
    rw [hb, hΦ]
    rfl
  · obtain ⟨z, hz⟩ := hΦm _ hy
    have hn := (H.mem_range_outEnd_iff (middle, z)).1 ⟨y, hz.symm⟩
    refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm z.1, mem_sphere_zero_iff_norm.2
      ((LinearIsometryEquiv.norm_map _ _).trans hn)⟩, injective_outEnd W ?_⟩
    refine (hb _).trans (.trans ?_ hz)
    exact congrArg h (Prod.ext rfl
      (Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)))

end BordismPresentation.Handle.IsHandlePieces
