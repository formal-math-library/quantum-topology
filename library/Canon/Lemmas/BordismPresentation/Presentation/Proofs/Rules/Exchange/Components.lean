/-
Components of the two ends of a bordism which one component of it joins.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Configure
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Translate

/-!
# Linked points

A point of the incoming surface is linked by a class to a point of the outgoing one when one
component of the bordism holds both.  For a handle of index one the outgoing components lie in
different components of the bordism: linking is then a map of components, whose fibres are those of
the two feet and single components.

## Main definitions

* `BordismPresentation.Surgery.Linked x z w`: the relation.
* `BordismPresentation.Surgery.Separated x`: the outgoing components are separated.

## Main results

* `Linked.mem`, `Linked.translate`, `Linked.comp`: its laws.
* `IsBelt.separated`: handles separate their outgoing components.
* `IsBelt.exists_feet`: the fibres.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open Manifold (halfLineMk)
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M N L' M' : ClosedOrientedManifold 2}

/-- One component of the bordism holds the point `z` of the incoming and `w` of the outgoing
surface. -/
def Linked (x : L ⟶ M) (z : L.carrier) (w : M.carrier) : Prop :=
  ∃ W : BordismB L M, x = Hom.mk W ∧ W.inEnd z ∈ connectedComponent (W.outEnd w)

/-- The components of the outgoing surface lie in different components of the bordism. -/
def Separated (x : L ⟶ M) : Prop :=
  ∀ W : BordismB L M, x = Hom.mk W →
    ∃ U : C(W.carrier, ConnectedComponents M.carrier), ∀ w, U (W.outEnd w) = ↑w

/-- A continuous map into a totally disconnected space is constant on components. -/
theorem apply_eq_of_mem_connectedComponent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] (f : C(X, Y)) {a b : X} (h : b ∈ connectedComponent a) :
    f b = f a :=
  TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
    (isPreconnected_connectedComponent.image f f.continuous.continuousOn)
    ⟨b, h, rfl⟩ ⟨a, mem_connectedComponent, rfl⟩

namespace Linked

variable {x : L ⟶ M} {z z' : L.carrier} {w w' : M.carrier}

/-- The relation in any bordism of the class. -/
theorem mem_rep (h : Linked x z w) {W : BordismB L M} (e : x = Hom.mk W) :
    W.inEnd z ∈ connectedComponent (W.outEnd w) := by
  obtain ⟨W', e', hW⟩ := h
  obtain ⟨ψ, hin, hout⟩ :=
    BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 (e'.symm.trans e))
  rw [← show ψ (W'.inEnd z) = W.inEnd z from hin z,
    ← show ψ (W'.outEnd w) = W.outEnd w from hout w]
  exact ψ.continuous.image_connectedComponent_subset _ ⟨_, hW, rfl⟩

/-- The relation depends only on the components. -/
theorem congr (h : Linked x z w) (hz : z' ∈ connectedComponent z)
    (hw : w' ∈ connectedComponent w) : Linked x z' w' := by
  obtain ⟨W, e, hW⟩ := h
  refine ⟨W, e, ?_⟩
  rw [← connectedComponent_eq (W.outEnd.continuous.image_connectedComponent_subset w ⟨_, hw, rfl⟩),
    connectedComponent_eq hW]
  exact W.inEnd.continuous.image_connectedComponent_subset z ⟨_, hz, rfl⟩

/-- A separated class links a point to one component. -/
theorem mem (hx : Separated x) (h : Linked x z w) (h' : Linked x z w') :
    w' ∈ connectedComponent w := by
  obtain ⟨W, e, hW⟩ := h
  obtain ⟨U, hU⟩ := hx W e
  refine ConnectedComponents.coe_eq_coe'.1 ?_
  rw [← hU w, ← hU w', ← apply_eq_of_mem_connectedComponent U hW,
    ← apply_eq_of_mem_connectedComponent U (h'.mem_rep e)]

/-- Translations keep linking. -/
theorem translate (h : Linked x z w) {x' : L' ⟶ M'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (hc : x ≫ (Hom.ofDiffeo g hg : M ⟶ M') = (Hom.ofDiffeo f hf : L ⟶ L') ≫ x') :
    Linked x' (f z) (g w) := by
  obtain ⟨W, rfl, hW⟩ := h
  obtain ⟨W', rfl⟩ := Hom.exists_rep x'
  obtain ⟨ψ, hin, hout⟩ := BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1
    (((Hom.mk_comp_ofDiffeo W g hg).symm.trans hc).trans (Hom.ofDiffeo_comp_mk W' f hf) :
      (Hom.mk (W.relabelOut g hg) : L ⟶ M') = Hom.mk (W'.relabelIn f hf)))
  refine ⟨W', rfl, ?_⟩
  have h1 : ψ (W.inEnd z) = W'.inEnd (f z) := hin z
  have h2 : ψ (W.outEnd w) = W'.outEnd (g w) := by
    have h' : ψ (W.outEnd (g.symm (g w))) = W'.outEnd (g w) := hout (g w)
    rwa [g.symm_apply_apply] at h'
  rw [← h1, ← h2]
  exact ψ.continuous.image_connectedComponent_subset _ ⟨_, hW, rfl⟩

/-- Linking composes. -/
theorem comp {y : M ⟶ N} {v : N.carrier} (h : Linked x z w) (h' : Linked y w v) :
    Linked (x ≫ y) z v := by
  obtain ⟨W₁, rfl, h₁⟩ := h
  obtain ⟨W₂, rfl, h₂⟩ := h'
  obtain ⟨X, e⟩ := Hom.exists_rep (CategoryStruct.comp (X := L) (Y := M) (Z := N) (Hom.mk W₁)
    (Hom.mk W₂))
  obtain ⟨j₁, j₂, hX⟩ := Hom.mk_comp_mk_eq_mk_iff.1 e.symm
  have h0 : Manifold.halfLineCoord (halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin : j₁ (W₁.inEnd z) = X.inEnd z := by
    obtain ⟨ε, hε, he⟩ := hX.exists_inCollar
    exact he (halfLineMk 0, z) (h0.trans_lt hε)
  have hout : j₂ (W₂.outEnd v) = X.outEnd v := by
    obtain ⟨ε, hε, he⟩ := hX.exists_outCollar
    exact he (halfLineMk 0, v) (h0.trans_lt hε)
  refine ⟨X, e.symm, ?_⟩
  have k₁ := hX.continuous_left.image_connectedComponent_subset _ ⟨_, h₁, rfl⟩
  have k₂ := hX.continuous_right.image_connectedComponent_subset _ ⟨_, h₂, rfl⟩
  rw [show j₁ (W₁.outEnd w) = j₂ (W₂.inEnd w) from (hX.eq_iff _ _).2 ⟨w, rfl, rfl⟩, hin] at k₁
  rw [hout] at k₂
  rwa [connectedComponent_eq k₂]

end Linked

/-- An ascending class links every incoming point. -/
theorem exists_linked {x : L ⟶ M} (hx : ∀ W, x = Hom.mk W → Handle.IsAscending W)
    (z : L.carrier) : ∃ w, Linked x z w := by
  obtain ⟨W, e⟩ := Hom.exists_rep x
  obtain ⟨w, p, -⟩ := (hx W e.symm).exists_lift z
  exact ⟨w, W, e.symm, (isPreconnected_range p.continuous).subset_connectedComponent
    ⟨1, p.target⟩ ⟨0, p.source⟩⟩

end BordismPresentation.Surgery

namespace BordismPresentation.Handle.IsHandlePieces

open BordismPresentation.Surgery

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h)
include H

/-- A point of the outgoing surface over the solid cylinder is joined to one over the outside of
either foot by a preconnected set along the side of the solid cylinder and the radius. -/
theorem exists_rim_preconnected {w : M.carrier}
    {q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1} (hw : W.outEnd w = h q) (i : Bool) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (S : Set M.carrier), 1 < ‖v‖ ∧ IsPreconnected S ∧ w ∈ S ∧
      (∀ w', W.outEnd w' = e (d i v, 1) → w' ∈ S) ∧
      ∀ w'' ∈ S, (∃ s ∈ uIcc q.1 (endPoint i), W.outEnd w'' = h (s, q.2)) ∨
        ∃ v', 1 ≤ ‖v'‖ ∧ W.outEnd w'' = e (d i v', 1) := by
  let o := (W.outEnd.continuous.isClosedEmbedding (injective_outEnd W)).isEmbedding.toHomeomorph
  have hdc : Continuous (d i) := (H.disc.isLocalDiffeomorph i).contMDiff.continuous
  have hq : ‖(q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    (H.mem_range_outEnd_iff q).1 ⟨w, hw⟩
  -- along the side of the solid cylinder, then out along the radius
  have hside : ∀ s : I, h (s, q.2) ∈ range W.outEnd := fun s =>
    (H.mem_range_outEnd_iff (s, q.2)).2 hq
  have hrad : ∀ s : I, e (d i ((1 + (s : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin 2))), 1) ∈
      range W.outEnd := fun s => H.mem_range_outEnd_top fun j v hv he => by
    have e' := congrArg norm (Prod.ext_iff.1 (@H.disc.injective (j, v) (i, _) he)).2
    rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (by linarith [s.2.1])] at e'
    linarith [s.2.1]
  let A : C(I, M.carrier) := ⟨fun s => o.symm ⟨h (s, q.2), hside s⟩, o.symm.continuous.comp
    ((H.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩
  let B : C(I, M.carrier) := ⟨fun s => o.symm ⟨_, hrad s⟩, o.symm.continuous.comp
    ((H.cylinder.continuous.comp ((hdc.comp ((continuous_const.add continuous_subtype_val).smul
      continuous_const)).prodMk continuous_const)).subtype_mk _)⟩
  have hA : ∀ s, W.outEnd (A s) = h (s, q.2) := fun s =>
    congrArg Subtype.val (o.apply_symm_apply _)
  have hB : ∀ s, W.outEnd (B s) = e (d i ((1 + (s : ℝ)) • (q.2 : EuclideanSpace ℝ (Fin 2))), 1) :=
    fun s => congrArg Subtype.val (o.apply_symm_apply _)
  have h2 : A (endPoint i) = B 0 := injective_outEnd W <| by rw [hA, hB, H.apply_end]; simp
  refine ⟨(2 : ℝ) • (q.2 : EuclideanSpace ℝ (Fin 2)), A '' uIcc q.1 (endPoint i) ∪ range B,
    by rw [norm_smul, hq]; norm_num,
    (isPreconnected_uIcc.image A A.continuous.continuousOn).union (A (endPoint i))
      ⟨_, right_mem_uIcc, rfl⟩ ⟨0, h2.symm⟩ (isPreconnected_range B.continuous),
    .inl ⟨q.1, left_mem_uIcc, injective_outEnd W ((hA _).trans hw.symm)⟩,
    fun w' hw' => .inr ⟨1, injective_outEnd W ?_⟩, ?_⟩
  · rw [hB, hw']
    norm_num
  · rintro w'' (⟨s, hs, rfl⟩ | ⟨s, rfl⟩)
    · exact .inl ⟨s, hs, hA s⟩
    · refine .inr ⟨_, ?_, hB s⟩
      rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (by linarith [s.2.1])]
      linarith [s.2.1]

/-- The outgoing components lie in different components of the bordism. -/
theorem exists_componentMap :
    ∃ U : C(W.carrier, ConnectedComponents M.carrier), ∀ w, U (W.outEnd w) = ↑w := by
  classical
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨T, hT, hTe, -⟩ := H.exists_topMap
  choose z' hz' hzd using exists_notMem_feet H.disc
  let κ : L.carrier → ConnectedComponents M.carrier := fun z => ↑(T ⟨z' z, hzd z⟩)
  have hκ : ∀ (z : L.carrier) (a : ((feet d)ᶜ : Set L.carrier)),
      (a : L.carrier) ∈ connectedComponent z → κ z = ↑(T a) := fun z a ha => by
    obtain ⟨γ⟩ := joined_of_mem_connectedComponent
      (connectedComponent_eq (hz' z) ▸ ha : (a : L.carrier) ∈ connectedComponent (z' z))
    obtain ⟨q, hq, -⟩ := exists_path_avoid_feet H.disc γ (hzd z) a.2
    refine (ConnectedComponents.coe_eq_coe'.2 ?_).symm
    refine (isPreconnected_range (hT.continuous.comp (q.continuous.subtype_mk hq))
      ).subset_connectedComponent ⟨0, congrArg T (Subtype.ext q.source)⟩
        ⟨1, congrArg T (Subtype.ext q.target)⟩
  have hκc : Continuous κ := continuous_iff_continuousAt.2 fun z =>
    (continuousAt_const (y := κ z)).congr (Filter.eventually_of_mem
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun y hy =>
        (hκ z ⟨z' y, hzd y⟩ (connectedComponent_eq hy ▸ hz' y)))
  have hfar : ∀ i v, 1 < ‖v‖ → d i v ∉ feet d := fun i v hv hm => by
    obtain ⟨i', w, hw, he⟩ := mem_iUnion.1 hm
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (@H.disc.injective (i', w) (i, v) he)
    linarith [mem_closedBall_zero_iff.1 hw]
  have hdi : ∀ i v, d i v ∈ connectedComponent (d i 0) := fun i v =>
    (isPreconnected_range (H.disc.isLocalDiffeomorph i).contMDiff.continuous
      ).subset_connectedComponent ⟨0, rfl⟩ ⟨v, rfl⟩
  -- a point over the solid cylinder has the value of both feet
  have key : ∀ (w : M.carrier) q, W.outEnd w = h q → ∀ i, κ (d i 0) = ↑w := fun w q hw i => by
    obtain ⟨v, S, hv, hS, hwS, hvS, -⟩ := H.exists_rim_preconnected hw i
    rw [hκ (d i 0) ⟨d i v, hfar i v hv⟩ (hdi i v)]
    exact ConnectedComponents.coe_eq_coe'.2 (hS.subset_connectedComponent hwS (hvS _ (hTe _)))
  let b₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := discBoundary 1
  obtain ⟨w₀, hw₀⟩ := (H.mem_range_outEnd_iff (0, b₀)).2
    ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe 1))
  obtain ⟨U, hU⟩ := Handle.exists_extension H.disc H.cylinder H.continuous H.injective H.cover
    (H.apply_end false) (H.apply_end true) H.meet ⟨κ, hκc⟩
    ⟨(Path.refl _).cast rfl ((key w₀ _ hw₀ true).trans (key w₀ _ hw₀ false).symm)⟩
  refine ⟨U, fun w => ?_⟩
  rcases (H.cover.symm ▸ mem_univ (W.outEnd w) : W.outEnd w ∈ range e ∪ range h) with
    ⟨⟨z, t⟩, hp⟩ | ⟨q, hq⟩
  · obtain rfl : t = 1 := H.eq_one_of_outEnd hp.symm
    rw [← hp, hU]
    by_cases hz : z ∈ feet d
    · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hz
      refine Eq.trans ?_ (key w (endPoint i, ⟨v, hv⟩)
        (hp.symm.trans (H.apply_end i ⟨v, hv⟩).symm) i)
      exact (apply_eq_of_mem_connectedComponent (⟨κ, hκc⟩ : C(L.carrier, _)) (hdi i v))
    · refine (hκ z ⟨z, hz⟩ mem_connectedComponent).trans ?_
      exact congrArg _ (injective_outEnd W ((hTe _).trans hp))
  · have hc : Continuous fun s : I => U (h (s, q.2)) :=
      U.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have h0 : U (h q) = κ (d false 0) := by
      refine (apply_eq_of_mem_connectedComponent ⟨_, hc⟩
        (PreconnectedSpace.connectedComponent_eq_univ (0 : I) ▸ mem_univ q.1 :
          q.1 ∈ connectedComponent (0 : I))).trans ?_
      show U (h (endPoint false, q.2)) = _
      rw [H.apply_end, hU]
      exact apply_eq_of_mem_connectedComponent (⟨κ, hκc⟩ : C(L.carrier, _)) (hdi false _)
    rw [← hq, h0, key w q hq.symm false]

end BordismPresentation.Handle.IsHandlePieces

namespace BordismPresentation.Surgery

variable {L M : ClosedOrientedManifold 2} {x : L ⟶ M} {γ : C(Circle, M.carrier)}

/-- A handle of index one separates. -/
theorem IsBelt.separated (hx : IsBelt x γ) : Separated x := by
  intro W' e'
  obtain ⟨W, d, e, h, eW, H, -⟩ := hx.exists_handlePieces
  obtain ⟨U, hU⟩ := H.exists_componentMap
  obtain ⟨ψ, hin, hout⟩ :=
    BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 (e'.symm.trans eW))
  exact ⟨U.comp ⟨ψ, ψ.continuous⟩, fun w => (congrArg U (hout w)).trans (hU w)⟩

/-- **The fibres of a handle.**  A handle with feet `d` and belt `γ` links both feet to the
component of the belt, and points of two components are linked to one only if these are the
components of the feet. -/
theorem IsBelt.exists_feet (hx : IsBelt x γ) :
    ∃ (W : BordismB L M) (d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier)
      (e : L.carrier × I → W.carrier)
      (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier),
      x = Hom.mk W ∧ IsHandlePieces W d e h ∧
        (∀ u, W.outEnd (γ u) = h (⟨1 / 2, by norm_num, by norm_num⟩, discBoundary u)) ∧
        (∀ i, Linked x (d i 0) (γ 1)) ∧
        ∀ {z z' w}, Linked x z w → Linked x z' w → z' ∉ connectedComponent z →
          ∃ i, d i 0 ∈ connectedComponent z ∧ d (!i) 0 ∈ connectedComponent z' := by
  obtain ⟨W, d, e, h, eW, H, hγ⟩ := hx.exists_handlePieces
  refine ⟨W, d, e, h, eW, H, hγ, fun i => ⟨W, eW, ?_⟩, fun {z z' w} hz hz' hne => ?_⟩
  · have h1 : h (endPoint i, ⟨0, by simp⟩) ∈ connectedComponent (W.outEnd (γ 1)) :=
      have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      (isPreconnected_range H.continuous).subset_connectedComponent ⟨_, (hγ 1).symm⟩ ⟨_, rfl⟩
    rw [connectedComponent_eq h1, H.apply_end]
    exact H.cylinder.inEnd_mem_connectedComponent (d i 0, 1)
  · have h1 := hz.mem_rep eW
    have h2 := hz'.mem_rep eW
    have hc := connectedComponent_eq h1
    rw [hc] at h2
    obtain ⟨i, hi⟩ := H.connectedComponent_inEnd h2 hne
    obtain ⟨j, hj⟩ := H.connectedComponent_inEnd
      (show W.inEnd z ∈ connectedComponent (W.inEnd z') from
        connectedComponent_eq h2 ▸ mem_connectedComponent)
      fun hm => hne (connectedComponent_eq hm ▸ mem_connectedComponent)
    refine ⟨i, hi, ?_⟩
    obtain rfl | rfl : j = i ∨ j = !i := by cases i <;> cases j <;> simp
    · exact absurd (connectedComponent_eq hi ▸ connectedComponent_eq hj ▸ mem_connectedComponent :
        z' ∈ connectedComponent z) hne
    · exact hj

end BordismPresentation.Surgery
