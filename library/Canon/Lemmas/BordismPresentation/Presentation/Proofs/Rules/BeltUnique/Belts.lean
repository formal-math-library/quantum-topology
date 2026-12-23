/-
Two belts of one separating handle are the same circle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Components
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Configure

/-!
# Belts of one class

A class of a handle of index one which joins two components of the incoming surface has one belt
up to homotopy and reversal: a second one bounds in the bordism of the first, so the uniqueness
of the belt applies in both orders.

## Main results

* `BordismPresentation.Surgery.IsBelt.sameCircle`: two belts are the same circle.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M : ClosedOrientedManifold 2} {x : L ⟶ M}

/-- A belt is null-homotopic in every bordism of its class. -/
theorem IsBelt.nullhomotopic_outEnd {δ : C(Circle, M.carrier)} (hδ : IsBelt x δ)
    {W : BordismB L M} (e : x = Hom.mk W) : (W.outEnd.comp δ).Nullhomotopic := by
  obtain ⟨W₂, d, c, h, eW₂, H, hδh⟩ := hδ.exists_handlePieces
  obtain ⟨y, hy⟩ := H.exists_joined_inEnd (h (middle, ⟨0, by simp⟩))
  refine SameCircle.nullhomotopic
    ((Carried.sameCircle (.some ⟨W₂, eW₂, .inl ?_⟩) e) : SameCircle
      (W.inEnd.comp (ContinuousMap.const Circle y)) (W.outEnd.comp δ))
    ⟨W.inEnd y, .refl _⟩
  refine (ContinuousMap.homotopic_const_iff.2 hy).trans ?_
  have hv : ∀ p : I × Circle, (p.1 : ℝ) • (discBoundary p.2 : EuclideanSpace ℝ (Fin 2)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul,
      show ‖(discBoundary p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 from
        (LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe _),
      mul_one, Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2
  refine ⟨{
    toFun := fun p => h (middle, ⟨_, hv p⟩)
    continuous_toFun := H.continuous.comp (continuous_const.prodMk
      (((continuous_subtype_val.comp continuous_fst).smul
        ((Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).comp
          continuous_snd)).subtype_mk _))
    map_zero_left := fun u => by simp
    map_one_left := fun u => ?_ }⟩
  refine Eq.trans ?_ (hδh u).symm
  exact congrArg h (Prod.ext rfl (Subtype.ext (by simp)))

/-- A belt in a component of the outgoing surface, read in another bordism of its class with
pieces of which the feet are in two components: it is null-homotopic or the belt there. -/
theorem IsBelt.nullhomotopic_or_sameCircle {W : BordismB L M}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {c : L.carrier × I → W.carrier}
    {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
    (H : IsHandlePieces W d c h) (e : x = Hom.mk W)
    (hd : d true 0 ∉ connectedComponent (d false 0)) {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {ι : C(S.carrier, M.carrier)} (hι : IsEmbedding ι)
    (hιr : IsClopen (range ι)) {γ δ : C(Circle, S.carrier)}
    (hγ : ∀ u, W.outEnd (ι (γ u)) = h (middle, discBoundary u)) (hδ : IsBelt x (ι.comp δ)) :
    δ.Nullhomotopic ∨ SameCircle δ γ := by
  obtain ⟨W₂, d₂, c₂, h₂, -, H₂, hδh⟩ := hδ.exists_handlePieces
  exact H.nullhomotopic_or_sameCircle_of_outEnd hι hιr hd hγ
    (δ.continuous.isClosedEmbedding (Injective.of_comp (f := ι)
      (isEmbedding_of_belt H₂ hδh).injective)).isEmbedding (hδ.nullhomotopic_outEnd e)

/-- **Two belts of one class are the same circle**, when the class links two components of the
incoming surface to that of the first belt. -/
theorem IsBelt.sameCircle {γ δ : C(Circle, M.carrier)} (hγ : IsBelt x γ) (hδ : IsBelt x δ)
    {z z' : L.carrier} (hz : Linked x z (γ 1)) (hz' : Linked x z' (γ 1))
    (hne : z' ∉ connectedComponent z) {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {ι : C(S.carrier, M.carrier)} (hι : IsEmbedding ι) (hιr : IsClopen (range ι))
    (hγS : γ 1 ∈ range ι) : SameCircle γ δ := by
  obtain ⟨W, d, c, h, e, H, hγh, -, hfeet⟩ := hγ.exists_feet
  obtain ⟨W₂, d₂, c₂, h₂, e₂, H₂, hδh, hlink, hfeet₂⟩ := hδ.exists_feet
  obtain ⟨i, hi, hi'⟩ := hfeet hz hz' hne
  obtain ⟨j, hj, hj'⟩ := hfeet₂ hz hz' hne
  have hdist : ∀ {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {i : Bool},
      d i 0 ∈ connectedComponent z → d (!i) 0 ∈ connectedComponent z' →
      d true 0 ∉ connectedComponent (d false 0) := fun {d i} h₁ h₂ hm => hne <| by
    have hmm : d (!i) 0 ∈ connectedComponent (d i 0) := by
      cases i
      · exact hm
      · exact connectedComponent_eq hm ▸ mem_connectedComponent
    rw [connectedComponent_eq h₁, connectedComponent_eq hmm, ← connectedComponent_eq h₂]
    exact mem_connectedComponent
  have hδ1 : δ 1 ∈ connectedComponent (γ 1) :=
    hz.mem hγ.separated ((hlink j).congr (connectedComponent_eq hj ▸ mem_connectedComponent)
      mem_connectedComponent)
  have hlift : ∀ {α : C(Circle, M.carrier)}, α 1 ∈ range ι →
      ∃ α₀ : C(Circle, S.carrier), ι.comp α₀ = α := fun {α} hα => by
    have hsub := (isPreconnected_range α.continuous).subset_isClopen hιr
      ⟨α 1, mem_range_self 1, hα⟩
    exact ⟨⟨fun u => hι.toHomeomorph.symm ⟨α u, hsub (mem_range_self u)⟩,
      hι.toHomeomorph.symm.continuous.comp (α.continuous.subtype_mk _)⟩,
      ContinuousMap.ext fun u => congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)⟩
  obtain ⟨γ₀, rfl⟩ := hlift hγS
  obtain ⟨δ₀, rfl⟩ := hlift (hιr.connectedComponent_subset hγS hδ1)
  refine SameCircle.map ?_ ι
  rcases IsBelt.nullhomotopic_or_sameCircle H e (hdist hi hi') hι hιr hγh hδ with hδn | hh
  · rcases IsBelt.nullhomotopic_or_sameCircle H₂ e₂ (hdist hj hj') hι hιr hδh hγ with hγn | hh
    · exact sameCircle_of_nullhomotopic hγn hδn
        (PreconnectedSpace.connectedComponent_eq_univ (γ₀ 1) ▸ mem_univ (δ₀ 1))
    · exact hh
  · exact hh.symm

end BordismPresentation.Surgery
