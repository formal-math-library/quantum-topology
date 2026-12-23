/-
Y-graphs of a cobordism in placed handlebodies of genus three with connected complement.
-/
import Canon.Lemmas.Clasper.ExtendOne
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalSign
import Canon.Lemmas.FiniteTypeFoundations.Capping.Positive
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Engulfing Y-graphs

Space less three vertical lines embeds in a cobordism over every Y-graph, so that the placed
handlebody of genus three holds a copy of the Y-graph with the same solid tori, some of them run
backwards.  The placed handlebody is vertically convex about height zero, so its complement in the
punctured space is connected, and removing finitely many disjoint copies does not disconnect the
interior of a cobordism.

## Main definitions and results

* `FiniteTypeFoundations.modelOpen`, `FiniteTypeFoundations.modelCore`.
* `FiniteTypeFoundations.exists_engulfing`: a Y-graph in a placed handlebody;
  `exists_engulfing_of_model`: the same for a given flat model.
* `FiniteTypeFoundations.isPreconnected_interior_diff`: the complement of copies is connected.
-/

open AlgebraicTopology Set Topology TopManifold Clasper Metric
open DoubleModels (reflect reflect_reflect)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- Space less the three lines through the holes of the leaves of the flat Y-clasper. -/
def modelOpen : Set Space := toSpace.symm ⁻¹' flatYPunctured

/-- The placed handlebody of genus three. -/
def modelCore : Set Space := capPlace '' standardHandlebody 3

theorem isOpen_modelOpen : IsOpen modelOpen :=
  isOpen_flatYPunctured.preimage toSpace.symm.continuous

theorem isCompact_modelCore : IsCompact modelCore :=
  (isCompact_standardHandlebody 3).image_of_continuousOn continuousOn_capPlace

theorem modelCore_subset_modelOpen : modelCore ⊆ modelOpen := by
  rintro _ ⟨q, hq, rfl⟩
  show toSpace.symm (toSpace (handlebodyPlacement q)) ∈ flatYPunctured
  rw [toSpace.symm_apply_apply]
  exact mapsTo_handlebodyPlacement hq

/-! ### The complement in the model -/

/-- The height of a placed point. -/
theorem handlebodyPlacement_fst (q : Space) : (handlebodyPlacement q).1 = 30 * q 1 := by
  rw [handlebodyPlacement]
  split_ifs <;> rfl

/-- The placed handlebody is vertically convex about height zero. -/
theorem mem_image_of_abs_le {h h' : ℝ} {w : ℂ}
    (hm : (h, w) ∈ handlebodyPlacement '' standardHandlebody 3) (hh : |h'| ≤ |h|) :
    (h', w) ∈ handlebodyPlacement '' standardHandlebody 3 := by
  obtain ⟨q, ⟨h0, h1, hq⟩, e⟩ := hm
  have e1 : 30 * q 1 = h := (handlebodyPlacement_fst q).symm.trans (congrArg Prod.fst e)
  have e2 : (handlebodyPlacement q).2 = w := congrArg Prod.snd e
  set p : Space := !₂[q 0, h' / 30, q 2]
  have hp0 : p 0 = q 0 := rfl
  have hp1 : p 1 = h' / 30 := rfl
  have hp2 : p 2 = q 2 := rfl
  have hle : |p 1| ≤ |q 1| := by
    rw [← e1, abs_mul] at hh
    rw [hp1, abs_div]
    norm_num at hh ⊢
    linarith
  refine ⟨p, ⟨hp0 ▸ h0, hle.trans h1, ?_⟩, ?_⟩
  · rw [hp2]
    rcases hq with hz | ⟨hz, i, hi⟩
    · exact Or.inl hz
    · refine Or.inr ⟨hz, i, le_trans ?_ hi⟩
      have := sq_le_sq.2 hle
      simp only [coreDistSq, handleCoord, hp0, hp2]
      linarith
  · refine Prod.ext ((handlebodyPlacement_fst p).trans (by rw [hp1]; ring)) ?_
    rw [← e2, handlebodyPlacement, handlebodyPlacement, hp2]
    split_ifs
    · simp [hp0]
    · simp [windowPoint, slotRot, handleCoord, hp0, hp2]

/-- The placed handlebody lies at heights of at most thirty. -/
theorem abs_le_of_mem_image {h : ℝ} {w : ℂ}
    (hm : (h, w) ∈ handlebodyPlacement '' standardHandlebody 3) : |h| ≤ 30 := by
  obtain ⟨q, hq, e⟩ := hm
  have e1 : 30 * q 1 = h := (handlebodyPlacement_fst q).symm.trans (congrArg Prod.fst e)
  rw [← e1, abs_mul]
  norm_num
  linarith [hq.2.1]

/-- The punctured space less the placed handlebody is connected. -/
theorem isPreconnected_modelOpen_diff : IsPreconnected (modelOpen \ modelCore) := by
  set C := handlebodyPlacement '' standardHandlebody 3
  set Q : Set ℂ := (range fun k : Fin 3 => (26 / 5 : ℂ) * slotDir k)ᶜ with hQdef
  have hQ : IsPreconnected Q :=
    ((finite_range _).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hmemQ : ∀ {w : ℂ}, w ∈ Q ↔ ∀ h : ℝ, (h, w) ∈ flatYPunctured := fun {w} => by
    simp only [hQdef, mem_compl_iff, mem_range, not_exists, flatYPunctured, mem_ofPred_eq]
    exact ⟨fun H _ k e => H k e.symm, fun H k e => H 0 k e.symm⟩
  have hC : IsCompact C :=
    (isCompact_standardHandlebody 3).image_of_continuousOn continuousOn_handlebodyPlacement
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, w₀ ∉ Prod.snd '' C ∪ range fun k : Fin 3 =>
      (26 / 5 : ℂ) * slotDir k := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    have hu : IsCompact (univ : Set ℂ) := by
      rw [← eq_univ_of_forall hne]
      exact (hC.image continuous_snd).union (finite_range _).isCompact
    exact noncompact_univ ℂ hu
  rw [mem_union, not_or] at hw₀
  suffices hP : IsPreconnected (flatYPunctured \ C) by
    have e : modelOpen \ modelCore = toSpace '' (flatYPunctured \ C) := by
      rw [image_sdiff toSpace.injective, modelCore, image_image]
      exact congrArg₂ _ (toSpace.toEquiv.image_eq_preimage_symm flatYPunctured).symm rfl
    rw [e]
    exact hP.image _ toSpace.continuous.continuousOn
  refine isPreconnected_of_forall ((0 : ℝ), w₀) fun x ⟨hx, hxC⟩ => ?_
  obtain ⟨h, w⟩ := x
  have hwQ : w ∈ Q := hmemQ.2 fun _ => hx
  have hw₀Q : w₀ ∈ Q := hw₀.2
  obtain ⟨H, hH, hseg⟩ : ∃ H : ℝ, 30 < |H| ∧ ∀ h' ∈ uIcc h H, |h| ≤ |h'| := by
    rcases le_total 0 h with h0 | h0
    · refine ⟨h + 31, by rw [abs_of_nonneg (by linarith)]; linarith, fun h' hh' => ?_⟩
      rw [uIcc_of_le (by linarith)] at hh'
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hh'.1)]
      exact hh'.1
    · refine ⟨h - 31, by rw [abs_of_nonpos (by linarith)]; linarith, fun h' hh' => ?_⟩
      rw [uIcc_of_ge (by linarith)] at hh'
      rw [abs_of_nonpos h0, abs_of_nonpos (hh'.2.trans h0)]
      linarith [hh'.2]
  refine ⟨(uIcc h H ×ˢ {w} ∪ {H} ×ˢ Q) ∪ univ ×ˢ {w₀}, ?_, Or.inr ⟨trivial, rfl⟩,
    Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩), ?_⟩
  · rintro ⟨a, b⟩ ((⟨ha, rfl⟩ | ⟨rfl, hb⟩) | ⟨-, rfl⟩)
    · exact ⟨hmemQ.1 hwQ a, fun hm => hxC (mem_image_of_abs_le hm (hseg a ha))⟩
    · exact ⟨hmemQ.1 hb a, fun hm => hH.not_ge (abs_le_of_mem_image hm)⟩
    · exact ⟨hmemQ.1 hw₀Q a, fun hm => hw₀.1 ⟨_, hm, rfl⟩⟩
  · have h12 := IsPreconnected.union (H, w) (s := uIcc h H ×ˢ {w}) (t := {H} ×ˢ Q)
      ⟨right_mem_uIcc, rfl⟩ ⟨rfl, hwQ⟩ (isPreconnected_uIcc.prod isPreconnected_singleton)
      (isPreconnected_singleton.prod hQ)
    exact h12.union (H, w₀) (Or.inr ⟨rfl, hw₀Q⟩) ⟨trivial, rfl⟩
      (isPreconnected_univ.prod isPreconnected_singleton)

/-! ### Removing closed sets without disconnecting -/

/-- A closed set with an open neighbourhood which stays connected without it can be removed. -/
theorem isPreconnected_diff_of_nhds {α : Type*} [TopologicalSpace α] {S N C : Set α}
    (hS : IsPreconnected S) (hC : IsClosed C) (hN : IsOpen N) (hCN : C ⊆ N) (hNS : N ⊆ S)
    (hd : IsPreconnected (N \ C)) : IsPreconnected (S \ C) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  have key : ∀ u v, IsOpen u → IsOpen v → S \ C ⊆ u ∪ v → (S \ C) ∩ (u ∩ v) = ∅ → N \ C ⊆ u →
      S \ C ⊆ u ∨ S \ C ⊆ v := by
    intro u v hu hv huv he hNu
    have hcov : S ⊆ (u ∪ N) ∪ (v ∩ Cᶜ) := fun x hx => by
      by_cases hxC : x ∈ C
      · exact Or.inl (Or.inr (hCN hxC))
      · exact (huv ⟨hx, hxC⟩).imp Or.inl fun h => ⟨h, hxC⟩
    have hdisj : S ∩ ((u ∪ N) ∩ (v ∩ Cᶜ)) = ∅ := eq_empty_iff_forall_notMem.2 <| by
      rintro x ⟨hxS, hxu | hxN, hxv, hxC⟩
      · exact he.subset ⟨⟨hxS, hxC⟩, hxu, hxv⟩
      · exact he.subset ⟨⟨hxS, hxC⟩, hNu ⟨hxN, hxC⟩, hxv⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hS (u ∪ N) (v ∩ Cᶜ) (hu.union hN)
      (hv.inter hC.isOpen_compl) hcov hdisj with h | h
    · exact Or.inl fun x hx => (h hx.1).elim id fun hxN => hNu ⟨hxN, hx.2⟩
    · exact Or.inr fun x hx => (h hx.1).1
  intro u v hu hv huv he
  rcases isPreconnected_iff_subset_of_disjoint.1 hd u v hu hv
    ((sdiff_le_sdiff_right hNS).trans huv)
    (subset_empty_iff.1 ((inter_subset_inter_left _ (sdiff_le_sdiff_right hNS)).trans he.subset))
    with h | h
  · exact key u v hu hv huv he h
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h).symm

namespace Cobordism

variable {g f : ℕ} {M : Cobordism g f}

/-- **The interior less disjoint placed handlebodies is connected.** -/
theorem isPreconnected_interior_diff {ι : Type*} {E : ι → Space → M.carrier} (t : Finset ι)
    (hE : ∀ a, IsOpenEmbedding (modelOpen.domRestrict (E a)))
    (hint : ∀ a, E a '' modelOpen ⊆ manifoldInterior 3 M.carrier)
    (hd : Pairwise fun a b => Disjoint (E a '' modelOpen) (E b '' modelOpen)) :
    IsPreconnected (manifoldInterior 3 M.carrier \ ⋃ a ∈ t, E a '' modelCore) := by
  have := M.isTopologicalManifold.2.1
  have := M.compactSpace
  have := M.connectedSpace
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (isPreconnected_iff_preconnectedSpace.2
      M.isTopologicalManifold.pathConnectedSpace_manifoldInterior.connectedSpace.toPreconnectedSpace)
  | insert a t ha ih =>
    have hc : ContinuousOn (E a) modelOpen :=
      continuousOn_iff_continuous_domRestrict.2 (hE a).continuous
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    refine isPreconnected_diff_of_nhds ih (isCompact_modelCore.image_of_continuousOn
      (hc.mono modelCore_subset_modelOpen)).isClosed
      (range_domRestrict (E a) modelOpen ▸ (hE a).isOpen_range)
      (image_mono modelCore_subset_modelOpen) (fun x hx => ⟨hint a hx, ?_⟩) ?_
    · simp only [mem_iUnion, not_exists]
      intro b hb hxb
      have hab : a ≠ b := by
        rintro rfl
        exact ha hb
      exact disjoint_left.1 (hd hab) hx (image_mono modelCore_subset_modelOpen hxb)
    · rw [← InjOn.image_sdiff_subset (injOn_iff_injective.2 (hE a).injective)
        modelCore_subset_modelOpen]
      exact isPreconnected_modelOpen_diff.image _ (hc.mono sdiff_subset)

/-! ### Engulfing -/

/-- An interior piece carries positive maps to positive maps. -/
theorem InteriorPiece.carries_map_comp (P : M.InteriorPiece) {U : Set Space}
    {χ : Space → P.space.carrier} (hU : IsOpen U) (hc : ContinuousOn χ U) (hi : InjOn χ U)
    {q : Space} (hq : q ∈ U)
    (h : haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
      P.space.orientation.HasLocalSign χ q 1) :
    Carries spaceClass (localClass M.orientation) (P.map ∘ χ) q := by
  have := M.isTopologicalManifold.2.1
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨A, hA, hop⟩ := h
  obtain ⟨-, hA⟩ := hA.resolve_right fun h => absurd h.1 (by norm_num)
  set e := extChartAt (𝓡 3) (χ q)
  let Ac : Space ≃L[ℝ] Space := A.toContinuousLinearEquiv
  obtain ⟨hg, hint, hcl⟩ := P.isOrientedPiece.2 (χ q)
  rw [localClass_eq M.orientation ⟨P.map (χ q), hint⟩] at hcl
  have hT : IsOpen e.target := isOpen_extChartAt_target (χ q)
  have hiT : InjOn (P.map ∘ e.symm) e.target := fun a ha b hb hab => by
    rw [← e.right_inv ha, ← e.right_inv hb, P.isOrientedPiece.1.injective hab]
  have hqT : e (χ q) ∈ e.target := e.map_source (mem_extChartAt_source _)
  have hback : e.symm (e (χ q)) = χ q := e.left_inv (mem_extChartAt_source _)
  have hG : Carries spaceClass (localClass M.orientation) ((P.map ∘ e.symm) ∘ Ac)
      (Ac.symm (e (χ q))) := by
    have key : ∀ ν : ClassFamily 3 M.carrier, HasSimplexClass hg (P.map (χ q)) spaceOrientation
        (ν (P.map (χ q))) → Carries spaceClass ν (P.map ∘ e.symm) (e (χ q)) := fun ν hν => by
      rw [← congrArg P.map hback] at hν
      exact (hasSimplexClass_iff_carries hg hiT hT Subset.rfl hqT ν).1 hν
    let o₁ : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space)) :=
      P.space.orientation.toFun (χ q)
    let o₀ : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space)) :=
      (Manifold.Orientation.euclidean 3).toFun 0
    rcases _root_.Orientation.eq_or_eq_neg o₁ o₀ (Fintype.card_fin _) with hω | hω
    · have hdet : 0 < LinearMap.det (Ac.toLinearEquiv : Space →ₗ[ℝ] Space) :=
        (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).1 (hA.trans hω)
      have hs : Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
          (P.space.orientation.toFun (χ q)) = spaceOrientation :=
        (congrArg (fun o : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space)) =>
          Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) o) hω).trans
          (reindex_reindex_finCongr _ _)
      rw [hs] at hcl
      refine (carries_spaceClass_linear Ac hdet _).comp ?_
      rw [Ac.apply_symm_apply]
      exact key _ hcl
    · obtain ⟨R, hR, hRdet⟩ := exists_reflection_three
      have hdet : LinearMap.det (Ac.toLinearEquiv : Space →ₗ[ℝ] Space) < 0 :=
        (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).1 (hA.trans hω)
      let B : Space ≃L[ℝ] Space := Ac.trans R.toContinuousLinearEquiv
      have hBdet : 0 < LinearMap.det (B.toLinearEquiv : Space →ₗ[ℝ] Space) := by
        rw [show (B.toLinearEquiv : Space →ₗ[ℝ] Space) =
          (R : Space →ₗ[ℝ] Space).comp (Ac.toLinearEquiv : Space →ₗ[ℝ] Space) from rfl,
          LinearMap.det_comp]
        exact mul_pos_of_neg_of_neg (lt_of_eq_of_lt hRdet (by norm_num)) hdet
      have hs : Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
          (P.space.orientation.toFun (χ q)) = -spaceOrientation :=
        (congrArg (fun o : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space)) =>
          Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin) o) hω).trans
          ((Orientation.reindex_neg _ _).trans (congrArg Neg.neg (reindex_reindex_finCongr _ _)))
      rw [hs] at hcl
      have h1 := hcl.neg finrank_euclideanSpace_fin (by norm_num) hT hiT
      rw [show -(-spaceOrientation) = spaceOrientation from
        neg_neg (spaceOrientation : Module.Ray ℝ (Space [⋀^Fin 3]→ₗ[ℝ] ℝ))] at h1
      have hB : ∀ v, B v = reflect 3 (Ac v) := fun v => congrFun hR (Ac v)
      have h2 : Carries spaceClass spaceClass B (Ac.symm (e (χ q))) :=
        carries_spaceClass_linear B hBdet _
      have h3 : Carries (-spaceClass) (localClass M.orientation) (P.map ∘ e.symm)
          (e (χ q)) := by
        have := (key (-localClass M.orientation) h1).neg
        rwa [neg_neg] at this
      have hpt : reflect 3 (B (Ac.symm (e (χ q)))) = e (χ q) := by
        rw [hB, reflect_reflect, Ac.apply_symm_apply]
      refine ((h2.comp ((carries_spaceClass_reflect _).comp (g := P.map ∘ e.symm) ?_))).congr
        (Filter.Eventually.of_forall fun v => ?_)
      · rw [hpt]
        exact h3
      · show P.map (e.symm (reflect 3 (B v))) = P.map (e.symm (Ac v))
        rw [hB, reflect_reflect]
  let F : Space → Space := fun v => A.symm (e (χ v))
  let U₀ : Set Space := U ∩ χ ⁻¹' e.source
  have hU₀ : IsOpen U₀ := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source (χ q))
  have hq₀ : q ∈ U₀ := ⟨hq, mem_extChartAt_source _⟩
  have hFc : ContinuousOn F U₀ := Ac.symm.continuous.comp_continuousOn
    ((continuousOn_extChartAt (χ q)).comp (hc.mono inter_subset_left) fun _ hv => hv.2)
  have hFi : InjOn F U₀ := fun a ha b hb hab =>
    hi ha.1 hb.1 (e.injOn ha.2 hb.2 (A.symm.injective hab))
  refine ((carries_spaceClass_of_isOrientationPreservingAt hU₀ hFc hFi hq₀ hop).comp hG).congr
    (Filter.eventually_of_mem (hU₀.mem_nhds hq₀) fun v hv => ?_)
  show P.map (e.symm (Ac (A.symm (e (χ v))))) = P.map (χ v)
  rw [show Ac (A.symm (e (χ v))) = e (χ v) from A.apply_symm_apply _, e.left_inv hv.2]

/-- **A flat model is engulfed by a placed handlebody**: a positive copy of the punctured space
agrees with the model near its solid tori and has in the placed handlebody a model with the same
values there. -/
theorem InteriorPiece.exists_engulfing_of_model (P : M.InteriorPiece)
    {J : ℝ × ℂ → P.space.carrier} (hJi : InjOn J flatYDomain)
    (hJs : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J flatYDomain)
    (hJo : haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
      ∀ y ∈ flatYDomain, stdOr.PreservesAt P.space.orientation J y) :
    haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    ∃ (E : Space → M.carrier) (J' : ℝ × ℂ → P.space.carrier),
      IsOpenEmbedding (modelOpen.domRestrict E) ∧
      E '' modelOpen ⊆ P.map '' (J '' flatYDomain) ∧
      (∀ x ∈ modelOpen, Carries spaceClass (localClass M.orientation) E x) ∧
      InjOn J' flatYDomain ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J' flatYDomain ∧
      (∀ y ∈ flatYDomain, stdOr.PreservesAt P.space.orientation J' y) ∧
      EqOn J' J flatYTubeRegion ∧ P.map '' (J' '' flatYDomain) ⊆ E '' modelCore ∧
      ∀ y ∈ flatYTubeRegion, E (toSpace y) = P.map (J y) := by
  have := M.isTopologicalManifold.2.1
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨S₀, hS₀i, hS₀s, hS₀o, hS₀m, hS₀f⟩ := exists_flatYSqueeze
  obtain ⟨S, hSi, hSs, hSo, hSm, hSf⟩ := exists_handlebodySqueeze
  have hpl : MapsTo S flatYPunctured flatYPunctured := fun y hy => by
    obtain ⟨v, hv, e⟩ := hSm hy
    exact e ▸ mapsTo_handlebodyPlacement (interior_subset hv)
  -- the copy of the punctured space
  let χ : Space → P.space.carrier := J ∘ S₀ ∘ toSpace.symm
  have hsymm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ toSpace.symm := toSpace.symm.contDiff.contMDiff
  have hmaps : MapsTo toSpace.symm modelOpen flatYPunctured := fun _ hx => hx
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (J ∘ S₀) flatYPunctured :=
    hJs.comp hS₀s hS₀m
  have hχs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ modelOpen := hF.comp hsymm.contMDiffOn hmaps
  have hχi : InjOn χ modelOpen := fun a ha b hb e =>
    toSpace.symm.injective (hS₀i ha hb (hJi (hS₀m ha) (hS₀m hb) e))
  have hd : ∀ y ∈ flatYPunctured, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (J ∘ S₀) y := fun y hy =>
    (hF.contMDiffAt (isOpen_flatYPunctured.mem_nhds hy)).mdifferentiableAt (by simp)
  have hFo : ∀ y ∈ flatYPunctured, stdOr.PreservesAt P.space.orientation (J ∘ S₀) y :=
    fun y hy => (hJo _ (hS₀m hy)).comp (hS₀o y hy)
      ((hJs.contMDiffAt (isOpen_flatYDomain.mem_nhds (hS₀m hy))).mdifferentiableAt (by simp))
      ((hS₀s.contMDiffAt (isOpen_flatYPunctured.mem_nhds hy)).mdifferentiableAt (by simp))
  have hχd : ∀ x ∈ modelOpen, MDifferentiableAt (𝓡 3) (𝓡 3) χ x := fun x hx =>
    (hχs.contMDiffAt (isOpen_modelOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hχo : ∀ x ∈ modelOpen,
      (Manifold.Orientation.euclidean 3).PreservesAt P.space.orientation χ x := by
    intro x hx
    have h1 : stdOr.PreservesAt P.space.orientation (χ ∘ toSpace) (toSpace.symm x) :=
      (hFo _ hx).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        show J (S₀ y) = J (S₀ (toSpace.symm (toSpace y)))
        rw [toSpace.symm_apply_apply])
    have h2 := (preservesAt_toSpace (toSpace.symm x)).of_comp_right h1
      ((toSpace.apply_symm_apply x).symm ▸ hχd x hx)
      (toSpace.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    rwa [toSpace.apply_symm_apply] at h2
  have hemb : IsOpenEmbedding (modelOpen.domRestrict (P.map ∘ χ)) := by
    have h1 := isOpenEmbedding_domRestrict_of_injOn isOpen_flatYPunctured hF.continuousOn
      fun a ha b hb e => hS₀i ha hb (hJi (hS₀m ha) (hS₀m hb) e)
    exact P.isOrientedPiece.1.comp (h1.comp
      (toSpace.symm.toHomeomorph.sets rfl).isOpenEmbedding)
  -- the squeezed model
  have hsub := flatYDomain_subset_flatYPunctured
  refine ⟨P.map ∘ χ, (J ∘ S₀) ∘ S, hemb, ?_,
    fun x hx => P.carries_map_comp isOpen_modelOpen hχs.continuousOn hχi hx
      (hasLocalSign_of_preservesAt (hχo x hx) (hχd x hx) (Filter.eventually_of_mem
        (isOpen_modelOpen.mem_nhds hx) fun z hz => hχs.continuousOn.continuousAt
          (isOpen_modelOpen.mem_nhds hz))),
    fun a ha b hb e => hSi (hsub ha) (hsub hb)
      (hS₀i (hpl (hsub ha)) (hpl (hsub hb)) (hJi (hS₀m (hpl (hsub ha))) (hS₀m (hpl (hsub hb))) e)),
    hF.comp (hSs.mono hsub) fun y hy => hpl (hsub hy),
    fun y hy => (hFo _ (hpl (hsub hy))).comp (hSo y (hsub hy))
      (hd _ (hpl (hsub hy)))
      ((hSs.contMDiffAt (isOpen_flatYPunctured.mem_nhds (hsub hy))).mdifferentiableAt (by simp)),
    fun y hy => ?_, ?_, fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem J (hS₀m hx), rfl⟩
  · show J (S₀ (S y)) = J y
    rw [hSf hy, id_eq, hS₀f hy, id_eq]
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨v, hv, e⟩ := hSm (hsub hy)
    refine ⟨capPlace v, ⟨v, interior_subset hv, rfl⟩, ?_⟩
    show P.map (J (S₀ (toSpace.symm (toSpace (handlebodyPlacement v))))) = P.map (J (S₀ (S y)))
    rw [toSpace.symm_apply_apply, e]
  · show P.map (J (S₀ (toSpace.symm (toSpace y)))) = _
    rw [toSpace.symm_apply_apply, hS₀f hy, id_eq]

/-- **A Y-graph is engulfed by a placed handlebody**: a positive copy of the punctured space over
its neighbourhood has in the placed handlebody the place of a Y-graph with the same solid tori,
some of them run backwards. -/
theorem InteriorPiece.exists_engulfing (P : M.InteriorPiece) :
    haveI : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
    ∀ {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} (_ : G.IsYGraph)
      {U : Set P.space.carrier} {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
      (_ : G.IsSurgeryTube U κ),
    ∃ (E : Space → M.carrier) (U' : Set P.space.carrier)
      (κ' : Bool × Fin 3 → ℝ × ℂ → P.space.carrier)
      (σ : Bool × Fin 3 ≃ Fin G.numEdges × Bool) (s : Bool × Fin 3 → Bool),
      IsOpenEmbedding (modelOpen.domRestrict E) ∧ E '' modelOpen ⊆ P.map '' U ∧
      (∀ x ∈ modelOpen, Carries spaceClass (localClass M.orientation) E x) ∧
      IsYGraphTubes P.space.orientation U' κ' ∧ P.map '' U' ⊆ E '' modelCore ∧
      (∀ c q, E (toSpace (flatYTube c q)) = P.map (κ' c q)) ∧
      ∀ c, EqOn (κ' c) (κ (σ c) ∘ Clasper.turn (s c))
        ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) := by
  intro G hY U κ hκ
  have : T2Space P.space.carrier :=
    haveI := M.isTopologicalManifold.2.1
    P.isOrientedPiece.1.isEmbedding.t2Space
  obtain ⟨J, σ, s, hJi, hJs, hJo, hJU, hJκ⟩ := hκ.exists_flatYModel hY
  obtain ⟨E, J', hE, hEU, hEc, hJi', hJs', hJo', hJJ, hJ'E, hEJ⟩ :=
    P.exists_engulfing_of_model hJi hJs hJo
  obtain ⟨G', σ', hY', hκ'⟩ := exists_isYGraph_isSurgeryTube hJi' hJs' hJo'
  refine ⟨E, J' '' flatYDomain, fun c => J ∘ flatYTube c, σ, s, hE, hJU ▸ hEU, hEc,
    ⟨G', σ', hY', ?_⟩, hJ'E, fun c q => hEJ _ (flatYTube_mem_flatYTubeRegion c q), ?_⟩
  · rw [show (fun x => (fun c => J ∘ flatYTube c) (σ' x)) = fun x => J' ∘ flatYTube (σ' x) from
      funext fun x => funext fun q => (hJJ (flatYTube_mem_flatYTubeRegion (σ' x) q)).symm]
    exact hκ'
  · rintro c ⟨t, w⟩ ⟨-, hw⟩
    have hw' : ‖(Clasper.turn (s c) (t, w)).2‖ ≤ 1 :=
      (norm_turn_snd _ _).trans_le (mem_closedBall_zero_iff.1 hw)
    have e := hJκ c (Clasper.turn (s c) (t, w)).1 (Clasper.turn (s c) (t, w)).2 hw'
    rw [Prod.mk.eta, turn_turn] at e
    exact e.symm

end Cobordism

end FiniteTypeFoundations

end
