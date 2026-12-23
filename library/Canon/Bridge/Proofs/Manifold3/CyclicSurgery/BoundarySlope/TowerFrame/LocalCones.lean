/-
The two pieces of a flat split meet in cones about the points of the surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.FlatSplit

/-!
# The pieces of a flat split near the surface

About each point of the surface of a flat split there are small open neighbourhoods that meet the
surface and each of the two pieces in a contractible set: away from the collar the two half spaces
of a flat chart, in the collar the sectors on the two sides of a circle.  This is what the theorem
of Seifert and van Kampen for the two pieces needs.

## Main results

* `CyclicSurgery.exists_meet_nhd_of_starConvex`: cones in a chart with a boundary.
* `CyclicSurgery.Split.exists_meet_nhd`: the neighbourhoods for a flat split.
-/

open Set Metric Topology Real
open scoped NNReal

noncomputable section

namespace CyclicSurgery

/-- Two sets that read in a chart, possibly on a part of a vector space, as sets star convex about
a point have small open neighbourhoods there that meet both and their intersection in contractible
sets. -/
theorem exists_meet_nhd_of_starConvex {X : Type*} [TopologicalSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Hs V : Set E} (hV : IsOpen V) {χ : E → X}
    (hχ : IsOpenEmbedding fun x : ↥(V ∩ Hs) => χ x) {p : E} (hp : p ∈ V ∩ Hs) {A B : Set X}
    (hpA : χ p ∈ A) (hpB : χ p ∈ B) {ε : ℝ} (hε : 0 < ε)
    (hsA : StarConvex ℝ p ({x | χ x ∈ A} ∩ Hs ∩ ball p ε))
    (hsB : StarConvex ℝ p ({x | χ x ∈ B} ∩ Hs ∩ ball p ε)) :
    ∀ O ∈ 𝓝 (χ p), ∃ N : Set X, IsOpen N ∧ χ p ∈ N ∧ N ⊆ O ∧
      SimplyConnectedSpace ↥(N ∩ A) ∧ SimplyConnectedSpace ↥(N ∩ B) ∧
      IsPathConnected (N ∩ (A ∩ B)) := by
  intro O hO
  have hpre : ∀ᶠ x in 𝓝 p, x ∈ Hs → χ x ∈ O := by
    have h := hχ.continuous.continuousAt (x := ⟨p, hp⟩) hO
    rw [Filter.mem_map, mem_nhds_subtype] at h
    obtain ⟨w, hw, hwO⟩ := h
    filter_upwards [hw, hV.mem_nhds hp.1] with x hxw hxV hxH
    exact hwO (show (⟨x, hxV, hxH⟩ : ↥(V ∩ Hs)).1 ∈ w from hxw)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem hpre (hV.mem_nhds hp.1)) (ball_mem_nhds p hε))
  let N : Set X := (fun x : ↥(V ∩ Hs) => χ x) '' (Subtype.val ⁻¹' ball p δ)
  have key : ∀ S : Set X, χ p ∈ S → StarConvex ℝ p ({x | χ x ∈ S} ∩ Hs ∩ ball p ε) →
      SimplyConnectedSpace ↥(N ∩ S) := by
    intro S hpS hS
    let P : Set E := {x | χ x ∈ S} ∩ Hs ∩ ball p δ
    have hP : StarConvex ℝ p P := by
      have h : P = ({x | χ x ∈ S} ∩ Hs ∩ ball p ε) ∩ ball p δ := by
        ext x
        exact ⟨fun h => ⟨⟨h.1, (hball h.2).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      rw [h]
      exact hS.inter ((convex_ball p δ).starConvex (mem_ball_self hδ))
    have : ContractibleSpace P := hP.contractibleSpace ⟨p, ⟨hpS, hp.2⟩, mem_ball_self hδ⟩
    let φ : P → X := fun x => χ x
    have hφ : IsEmbedding φ := hχ.isEmbedding.comp
      (IsEmbedding.inclusion (show P ⊆ V ∩ Hs from fun x hx => ⟨(hball hx.2).1.2, hx.1.2⟩))
    have hrange : range φ = N ∩ S := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨⟨x.1, (hball x.2.2).1.2, x.2.1.2⟩, x.2.2, rfl⟩, x.2.1.1⟩
      · rintro ⟨⟨x, hx, rfl⟩, hS'⟩
        exact ⟨⟨x.1, ⟨hS', x.2.2⟩, hx⟩, rfl⟩
    rw [← hrange]
    exact hφ.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hAB : StarConvex ℝ p ({x | χ x ∈ A ∩ B} ∩ Hs ∩ ball p ε) := by
    have h : {x | χ x ∈ A ∩ B} ∩ Hs ∩ ball p ε =
        ({x | χ x ∈ A} ∩ Hs ∩ ball p ε) ∩ ({x | χ x ∈ B} ∩ Hs ∩ ball p ε) := by
      ext x
      exact ⟨fun h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, ⟨h.1.1.2, h.1.2⟩, h.2⟩,
        fun h => ⟨⟨⟨h.1.1.1, h.2.1.1⟩, h.1.1.2⟩, h.1.2⟩⟩
    rw [h]
    exact hsA.inter hsB
  have := key (A ∩ B) ⟨hpA, hpB⟩ hAB
  exact ⟨N, hχ.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val),
    ⟨⟨p, hp⟩, mem_ball_self hδ, rfl⟩,
    fun y ⟨x, hx, hxy⟩ => hxy ▸ (hball hx).1.1 x.2.2, key A hpA hsA, key B hpB hsB,
    isPathConnected_iff_pathConnectedSpace.2 inferInstance⟩

namespace Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The collar with the angles as coordinates is, on the part of positive height of a small open
set, an open embedding. -/
theorem exists_angleCollar (p : ℝ × ℝ × ℝ) :
    ∃ V : Set (ℝ × ℝ × ℝ), IsOpen V ∧ p ∈ V ∧
      IsOpenEmbedding fun x : ↥(V ∩ {x | 0 ≤ x.2.2}) =>
        S.collar ((Circle.exp x.1.1, Circle.exp x.1.2.1), x.1.2.2.toNNReal) := by
  have hloc : ∀ a : ℝ, ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ IsOpenEmbedding fun t : U => Circle.exp t := by
    intro a
    obtain ⟨e, ha, he⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph a
    exact ⟨e.source, e.open_source, ha, by
      have h := e.isOpenEmbedding_restrict
      rw [show (fun t : e.source => Circle.exp t) = e.source.domRestrict e from
        funext fun t => congrFun he t]
      exact h⟩
  obtain ⟨U₁, hU₁, h₁, he₁⟩ := hloc p.1
  obtain ⟨U₂, hU₂, h₂, he₂⟩ := hloc p.2.1
  refine ⟨U₁ ×ˢ (U₂ ×ˢ univ), hU₁.prod (hU₂.prod isOpen_univ), ⟨h₁, h₂, trivial⟩, ?_⟩
  let h : ↥(U₁ ×ˢ (U₂ ×ˢ univ) ∩ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) ≃ₜ (U₁ × U₂) × ℝ≥0 :=
    { toFun := fun x => ((⟨x.1.1, x.2.1.1⟩, ⟨x.1.2.1, x.2.1.2.1⟩), ⟨x.1.2.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.1.2, y.2), ⟨y.1.1.2, y.1.2.2, trivial⟩, y.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have e : (fun x : ↥(U₁ ×ˢ (U₂ ×ˢ univ) ∩ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) =>
      S.collar ((Circle.exp x.1.1, Circle.exp x.1.2.1), x.1.2.2.toNNReal)) =
      S.collar ∘ Prod.map (Prod.map (fun t : U₁ => Circle.exp t) fun t : U₂ => Circle.exp t) id ∘
        h := funext fun x => congrArg (fun r => S.collar ((_, _), r)) (Real.toNNReal_of_nonneg x.2.2)
  rw [e]
  exact S.isOpenEmbedding_collar.comp
    (((he₁.prodMap he₂).prodMap IsOpenEmbedding.id).comp h.isOpenEmbedding)

/-- **The pieces meet in cones.** About every point of the surface of a flat split small open
neighbourhoods meet the two pieces in simply connected sets and the surface in a path connected
one. -/
theorem exists_meet_nhd
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    {n : M} (hn : n ∈ S.pieceOne ∩ S.pieceTwo) :
    ∀ O ∈ 𝓝 n, ∃ N : Set M, IsOpen N ∧ n ∈ N ∧ N ⊆ O ∧
      SimplyConnectedSpace ↥(N ∩ S.pieceOne) ∧ SimplyConnectedSpace ↥(N ∩ S.pieceTwo) ∧
      IsPathConnected (N ∩ (S.pieceOne ∩ S.pieceTwo)) := by
  by_cases hc : n ∈ range S.collar
  · obtain ⟨⟨⟨u, v⟩, r⟩, rfl⟩ := hc
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    obtain ⟨b, rfl⟩ := Circle.exp_surjective v
    set p : ℝ × ℝ × ℝ := (a, b, r) with hp
    obtain ⟨V, hV, hpV, hemb⟩ := S.exists_angleCollar p
    let χ : ℝ × ℝ × ℝ → M := fun x =>
      S.collar ((Circle.exp x.1, Circle.exp x.2.1), x.2.2.toNNReal)
    have hχp : χ p = S.collar ((Circle.exp a, Circle.exp b), r) := by simp [χ, hp]
    have h0 : sin (S.num * b) = 0 := by
      rw [← TubedPosition.im_exp_pow]
      exact le_antisymm ((S.collar_mem_pieceOne _).1 hn.1) ((S.collar_mem_pieceTwo _).1 hn.2)
    obtain ⟨ε, hε, hsig⟩ := exists_ball_signs S.num p
    have hseg : ∀ x ∈ ball p ε, ∀ s t : ℝ, 0 ≤ s → 0 < t → s + t = 1 →
        s • p + t • x = p + t • (x - p) ∧ t ∈ Ioc (0 : ℝ) 1 ∧ p + t • (x - p) ∈ ball p ε := by
      intro x hx s t hs ht hst
      obtain rfl : s = 1 - t := by linarith
      exact ⟨by module, ⟨ht, by linarith⟩,
        (convex_ball p ε).add_smul_sub_mem (mem_ball_self hε) hx ⟨ht.le, by linarith⟩⟩
    have hmem₁ : ∀ x, χ x ∈ S.pieceOne ↔ sin (S.num * x.2.1) ≤ 0 := fun x => by
      rw [← TubedPosition.im_exp_pow]; exact S.collar_mem_pieceOne _
    have hmem₂ : ∀ x, χ x ∈ S.pieceTwo ↔ 0 ≤ sin (S.num * x.2.1) := fun x => by
      rw [← TubedPosition.im_exp_pow]; exact S.collar_mem_pieceTwo _
    intro O hO
    rw [← hχp] at hO hn ⊢
    refine exists_meet_nhd_of_starConvex (Hs := {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) hV hemb ⟨hpV, r.2⟩ hn.1 hn.2 hε
      ?_ ?_ O hO
    · refine (starConvex_iff_forall_pos
        (by exact ⟨⟨hn.1, r.2⟩, mem_ball_self hε⟩)).2 ?_
      rintro x ⟨⟨hxA, hxH⟩, hx⟩ s t hs ht hst
      obtain ⟨e, ht', hq⟩ := hseg x hx s t hs.le ht hst
      obtain ⟨⟨h1, -⟩, -, h3⟩ := hsig x hx t ht'
      rw [e]
      exact ⟨⟨(hmem₁ _).2 (h3 ((hmem₁ x).1 hxA)), h1 hxH⟩, hq⟩
    · refine (starConvex_iff_forall_pos
        (by exact ⟨⟨hn.2, r.2⟩, mem_ball_self hε⟩)).2 ?_
      rintro x ⟨⟨hxA, hxH⟩, hx⟩ s t hs ht hst
      obtain ⟨e, ht', hq⟩ := hseg x hx s t hs.le ht hst
      obtain ⟨⟨h1, -⟩, h2, -⟩ := hsig x hx t ht'
      rw [e]
      exact ⟨⟨(hmem₂ _).2 (h2 ((hmem₂ x).1 hxA)), h1 hxH⟩, hq⟩
  · obtain ⟨Φ, hnΦ, hΦ⟩ := hflat n hn hc
    have h0 : (Φ n).2 = 0 := le_antisymm ((hΦ n hnΦ).2.1 hn.2) ((hΦ n hnΦ).1.1 hn.1)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target _ (Φ.map_source hnΦ)
    have hsub : Φ.target ∩ univ ⊆ Φ.target := inter_subset_left
    have hemb : IsOpenEmbedding fun x : ↥(Φ.target ∩ univ) => Φ.symm x :=
      Φ.symm.isOpenEmbedding_restrict.comp
        (Homeomorph.setCongr (inter_univ Φ.target)).isOpenEmbedding
    have key : ∀ (T : Set M) (C : Set ℝ), Convex ℝ C → (0 : ℝ) ∈ C →
        (∀ y ∈ Φ.source, y ∈ T ↔ (Φ y).2 ∈ C) →
        StarConvex ℝ (Φ n) ({x | Φ.symm x ∈ T} ∩ univ ∩ ball (Φ n) ε) := by
      intro T C hC hC0 hT
      have e : {x | Φ.symm x ∈ T} ∩ univ ∩ ball (Φ n) ε =
          LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ ⁻¹' C ∩ ball (Φ n) ε := by
        rw [inter_univ]
        refine ext fun x => and_congr_left fun hx => ?_
        show Φ.symm x ∈ T ↔ x.2 ∈ C
        rw [hT _ (Φ.map_target (hball hx)), Φ.right_inv (hball hx)]
      rw [e]
      exact ((hC.linear_preimage _).inter (convex_ball _ _)).starConvex
        ⟨show (Φ n).2 ∈ C from h0 ▸ hC0, mem_ball_self hε⟩
    intro O hO
    have hnn := Φ.left_inv hnΦ
    rw [← hnn] at hO hn ⊢
    exact exists_meet_nhd_of_starConvex Φ.open_target hemb ⟨Φ.map_source hnΦ, trivial⟩ hn.1 hn.2 hε
      (key _ (Ici 0) (convex_Ici 0) self_mem_Ici fun y hy => (hΦ y hy).1)
      (key _ (Iic 0) (convex_Iic 0) self_mem_Iic fun y hy => (hΦ y hy).2) O hO

end Split

end CyclicSurgery

end
