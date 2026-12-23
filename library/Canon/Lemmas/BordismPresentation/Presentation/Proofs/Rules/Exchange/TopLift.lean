/-
Circles of the incoming surface lifted to the top of a handle of index one.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.BeltTube
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.HandleTrack
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces
import Canon.Lemmas.Topology.CircleIsotopy

/-!
# Lifting to the top of a handle

The incoming surface off the two closed feet of a handle of index one is the outgoing surface off
the side of the solid cylinder.  Circles of the outgoing surface which are homotopic along the
cylinder or along the side are homotopic, so the lift of the rim of a foot is the belt, and two
embedded circles with one image are the same circle.

## Main results

* `BordismPresentation.Surgery.sameCircle_of_range_eq`: circles with one image.
* `BordismPresentation.Handle.IsHandlePieces.exists_topMap`: the lift of the surface off the feet.
* `BordismPresentation.Handle.IsHandlePieces.sameCircle_of_rim`: the rims of the feet.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology BordismB

noncomputable section

namespace BordismPresentation

/-- Two embedded circles with the same image are the same circle. -/
theorem Surgery.sameCircle_of_range_eq {X : Type*} [TopologicalSpace X] {γ δ : C(Circle, X)}
    (hγ : IsEmbedding γ) (hδ : IsEmbedding δ) (h : range γ = range δ) :
    Surgery.SameCircle γ δ := by
  let θ : Circle ≃ₜ Circle :=
    (hγ.toHomeomorph.trans (Homeomorph.setCongr h)).trans hδ.toHomeomorph.symm
  have hθ : ∀ u, δ (θ u) = γ u := fun u =>
    congrArg Subtype.val (hδ.toHomeomorph.apply_symm_apply ⟨γ u, h ▸ mem_range_self u⟩)
  obtain ⟨ε, hε, G, hG, -, hG0, hG1⟩ := Circle.exists_isotopy_zpow θ
  have hγG : γ.Homotopic (δ.comp ⟨fun z => z ^ ε, continuous_zpow _⟩) :=
    ⟨{ toFun := fun p => δ (G p.1 p.2)
       continuous_toFun := δ.continuous.comp hG
       map_zero_left := fun u => by rw [hG0, hθ]
       map_one_left := fun u => congrArg δ (hG1 u) }⟩
  rcases hε with rfl | rfl
  · refine .inl (hγG.trans ?_)
    rw [show δ.comp ⟨fun z => z ^ (1 : ℤ), continuous_zpow _⟩ = δ from
      ContinuousMap.ext fun u => congrArg δ (zpow_one u)]
  · refine .inr (hγG.trans ?_)
    rw [show δ.comp ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩ =
      δ.comp (Homeomorph.inv Circle : C(Circle, Circle)) from
        ContinuousMap.ext fun u => congrArg δ (zpow_neg_one u)]

namespace Handle

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}

/-- A homotopy in the bordism through outgoing points is one in the outgoing surface. -/
theorem homotopic_of_outEnd {Z : Type*} [TopologicalSpace Z] {γ δ : C(Z, M.carrier)}
    (G : C(I × Z, W.carrier)) (hG : ∀ p, G p ∈ range W.outEnd)
    (h0 : ∀ u, G (0, u) = W.outEnd (γ u)) (h1 : ∀ u, G (1, u) = W.outEnd (δ u)) :
    γ.Homotopic δ := by
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
  exact ⟨{ toFun := fun p => o.symm ⟨G p, hG p⟩
           continuous_toFun := o.symm.continuous.comp (G.continuous.subtype_mk _)
           map_zero_left := fun u => o.symm_apply_eq.2 (Subtype.ext (h0 u))
           map_one_left := fun u => o.symm_apply_eq.2 (Subtype.ext (h1 u)) }⟩

namespace IsHandlePieces

variable {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}

/-- A point off the closed feet is off the open ones. -/
theorem ne_of_notMem_feet {x : L.carrier} (hx : x ∉ feet d) (i : Bool)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ < 1) : d i v ≠ x :=
  fun e => hx (mem_iUnion.2 ⟨i, v, mem_closedBall_zero_iff.2 hv.le, e⟩)

variable (H : IsHandlePieces W d e h)
include H

/-- The two closed feet form a compact set. -/
theorem isCompact_feet : IsCompact (feet d) :=
  isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image (H.disc.isLocalDiffeomorph i).contMDiff.continuous

/-- **The lift.**  The incoming surface off the closed feet is the outgoing surface off the side
of the solid cylinder, along the top of the cylinder. -/
theorem exists_topMap :
    ∃ T : ((feet d)ᶜ : Set L.carrier) → M.carrier, IsOpenEmbedding T ∧
      (∀ x, W.outEnd (T x) = e (x, 1)) ∧ range T = (W.outEnd ⁻¹' range h)ᶜ := by
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
  let T : ((feet d)ᶜ : Set L.carrier) → M.carrier := fun x =>
    o.symm ⟨e (x, 1), H.mem_range_outEnd_top (ne_of_notMem_feet x.2)⟩
  have hT : ∀ x, W.outEnd (T x) = e (x, 1) := fun x =>
    congrArg Subtype.val (o.apply_symm_apply _)
  have htop : IsEmbedding fun x : L.carrier => e (x, 1) :=
    ((H.cylinder.continuous.comp (Continuous.prodMk_left 1)).isClosedEmbedding
      fun a b hab => congrArg Prod.fst (H.cylinder.injective hab)).isEmbedding
  have hTr : range T = (W.outEnd ⁻¹' range h)ᶜ := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩ ⟨q, hq⟩
      obtain ⟨i, -, hi⟩ := H.exists_foot ((hT x).symm.trans hq.symm)
      exact x.2 (mem_iUnion.2 ⟨i, q.2, q.2.2, (congrArg Prod.fst hi).symm⟩)
    · obtain ⟨⟨x, t⟩, hp⟩ := (H.cover.symm ▸ mem_univ (W.outEnd y) :
        W.outEnd y ∈ range e ∪ range h).resolve_right hy
      obtain rfl : t = 1 := H.eq_one_of_outEnd hp.symm
      refine ⟨⟨x, fun hx => hy ?_⟩, injective_outEnd W ((hT _).trans hp)⟩
      obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(endPoint i, ⟨v, hv⟩), (H.apply_end i _).trans hp⟩
  refine ⟨T, ⟨IsEmbedding.of_comp (o.symm.continuous.comp ((H.cylinder.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const))).subtype_mk _)) W.outEnd.continuous
        (by
          rw [show W.outEnd ∘ T = (fun x => e (x, 1)) ∘ Subtype.val from funext hT]
          exact htop.comp IsEmbedding.subtypeVal), ?_⟩, hT, hTr⟩
  rw [hTr]
  exact ((isCompact_range H.continuous).isClosed.preimage W.outEnd.continuous).isOpen_compl

/-- A circle over the rim of a foot is the belt, up to reversal. -/
theorem sameCircle_of_rim {b c : C(Circle, M.carrier)}
    (hb : ∀ u, W.outEnd (b u) = h (⟨1 / 2, by norm_num, by norm_num⟩, Surgery.discBoundary u))
    (i : Bool) (hc : ∀ u, W.outEnd (c u) = e (d i (Surgery.discBoundary u), 1)) :
    Surgery.SameCircle c b := by
  refine .inl (homotopic_of_outEnd (W := W) ⟨fun p => h (projIcc 0 1 zero_le_one
    ((1 - p.1) * endPoint i + p.1 * (1 / 2)), Surgery.discBoundary p.2),
    H.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk
      (((Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).comp
        continuous_snd).subtype_mk _))⟩
    (fun p => (H.mem_range_outEnd_iff _).2 ?_) (fun u => ?_) fun u => ?_)
  · exact (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe _)
  · show h (projIcc 0 1 zero_le_one ((1 - ((0 : I) : ℝ)) * endPoint i + ((0 : I) : ℝ) * (1 / 2)),
      Surgery.discBoundary u) = W.outEnd (c u)
    rw [hc, ← H.apply_end]
    congr 2
    simp [projIcc_val]
  · show h (projIcc 0 1 zero_le_one ((1 - ((1 : I) : ℝ)) * endPoint i + ((1 : I) : ℝ) * (1 / 2)),
      Surgery.discBoundary u) = W.outEnd (b u)
    rw [hb]
    congr 2
    rw [projIcc_of_mem _ (by norm_num)]
    exact Subtype.ext (by norm_num)

end IsHandlePieces

end Handle

end BordismPresentation
