/-
A genus one diagram with one generator for a knot with a genus zero diagram.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.BendDiagram
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.SmoothHeegaard

/-!
# Stabilising a diagram without circles

A doubly pointed diagram of genus zero of a knot has a bend of its splitting in a chart away
from the knot and from the two discs of its arcs.  The two circles of the bend give an admissible
doubly pointed diagram of genus one of the same knot, whose only generator is the common point of
the two circles: so these diagrams join the diagrams without circles to those with circles.

## Main results

* `FloerAnalysis.Grid.exists_isKnotDiagramOf_genus_one`: in a three-manifold;
* `FloerAnalysis.Grid.exists_isKnotDiagramOf_genus_one_of_isDiagramOf`: in the three-sphere, from
  a diagram without circles of the knot-filtered complex.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.BirthModel Bridge.Stable
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Grid

open BendLevel Diag

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {H₁ H₂ : Set M}

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The upper edge of a half disc carries an injective continuous function. -/
theorem exists_injOn_upperEdge {D : closedBall (0 : ℂ) 1 → M} (hD : Topology.IsEmbedding D)
    {A : Set M} (hA : ∀ x, D x ∈ A ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) :
    ∃ a : M → ℝ, ContinuousOn a (range D ∩ A) ∧ InjOn a (range D ∩ A) := by
  classical
  refine ⟨extend D (fun x => (x : ℂ).re) fun _ => 0, ContinuousOn.mono ?_ inter_subset_left, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range D).domRestrict (extend D (fun x => (x : ℂ).re) fun _ => 0) =
        fun y => ((hD.toHomeomorph.symm y : closedBall (0 : ℂ) 1) : ℂ).re := funext fun y => by
      obtain ⟨x, hx⟩ := y.2
      have : hD.toHomeomorph.symm y = x := hD.toHomeomorph.symm_apply_eq.2 (Subtype.ext hx.symm)
      rw [domRestrict_apply, this, ← hx, hD.injective.extend_apply]
    rw [this]
    exact Complex.continuous_re.comp
      (continuous_subtype_val.comp hD.toHomeomorph.symm.continuous)
  · rintro _ ⟨⟨x, rfl⟩, hx⟩ _ ⟨⟨y, rfl⟩, hy⟩ e
    rw [hD.injective.extend_apply, hD.injective.extend_apply] at e
    obtain ⟨hx1, hx2⟩ := (hA x).1 hx
    obtain ⟨hy1, hy2⟩ := (hA y).1 hy
    refine congrArg D (Subtype.ext (Complex.ext e ?_))
    have h1 : (x : ℂ).re * (x : ℂ).re + (x : ℂ).im * (x : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hx1, one_pow]
    have h2 : (y : ℂ).re * (y : ℂ).re + (y : ℂ).im * (y : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hy1, one_pow]
    rw [e] at h1
    nlinarith [h1, h2]

variable [CompactSpace M] [ConnectedSpace M] {U V : Set M}
  {ψ : OpenPartialHomeomorph M Space}

omit [CompactSpace M] [ConnectedSpace M] in
/-- The frontier of a bend is the intersection of the two closed sides. -/
theorem IsBendIn.closure_inter_compl (h : IsBendIn U V ψ) : closure V ∩ Vᶜ = frontier V := by
  rw [h.isFlatSide_bend.isOpen.frontier_eq, sdiff_eq]

/-- A bend of a side of a smooth splitting cuts a smooth splitting of the next genus. -/
theorem IsBendIn.isSmoothHeegaardSplitting (h : IsBendIn U V ψ)
    (o : Manifold.Orientation (𝓡 3) M) {g : ℕ}
    (hs : Manifold3.IsSmoothHeegaardSplitting g (closure U) Uᶜ) :
    Manifold3.IsSmoothHeegaardSplitting (g + 1) (closure V) Vᶜ := by
  obtain ⟨d, K₁, K₂, -, hst, hd₁, hd₂, -⟩ :=
    exists_isStabilisation_of_isBend h.isFlatSide h.isBend
  have key := (Bridge.isSmoothHeegaardSplitting_of_isStabilisation o hs hst).image d.symm
  rw [← hd₁, ← hd₂, d.symm_image_image, d.symm_image_image] at key
  exact key

omit [CompactSpace M] [ConnectedSpace M] in
/-- A smooth splitting cut by a bend has a collar of its surface. -/
theorem IsBendIn.exists_collar (h : IsBendIn U V ψ) (o : Manifold.Orientation (𝓡 3) M) {g : ℕ}
    (hs : Manifold3.IsSmoothHeegaardSplitting g (closure V) Vᶜ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace E2 X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
        (oX.prod lineOrientation).Preserves o C ∧ (∀ p t, C (p, t) ∈ closure V ↔ t ≤ 0) ∧
        (∀ p t, C (p, t) ∈ Vᶜ ↔ 0 ≤ t) ∧ range (level C) = frontier V ∧
        Surface.IsOfType X g 0 0 := by
  set f := Bridge.defectFunction g
  obtain ⟨u, hu⟩ := Bridge.exists_isSideBicollar_of_isSmoothHandlebody hs.isSmoothHandlebody_fst
  have hV := h.isFlatSide_bend
  have hlev : range (level u) = frontier V := by
    refine hu.frontier_eq.symm.trans ?_
    rw [frontier, closure_closure, hV.interior_closure, hV.isOpen.frontier_eq]
  have hemb : Topology.IsEmbedding (level u) := (Continuous.isClosedEmbedding
    (hu.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (hu.injective e)).isEmbedding
  have hr : range (level u) = closure V ∩ Vᶜ := hlev.trans h.closure_inter_compl.symm
  have hconn : ConnectedSpace f.ZeroSet := by
    have hc := (Surface.StandardModel.isPathConnected_carrier g).isConnected
    rw [Surface.StandardModel.carrier_eq_zeroSet] at hc
    exact isConnected_iff_connectedSpace.1 hc
  obtain ⟨c⟩ := f.nonempty_levelCollar
    ((Surface.StandardModel.carrier_eq_zeroSet g) ▸
      (Surface.StandardModel.isCompact_carrier g).isBounded)
  obtain ⟨o₀, -⟩ := c.exists_orientation
  obtain ⟨oX, hoX⟩ := exists_orientation_preserves_collar
    (Manifold.Orientation.ofOther o₀) o hu.isLocalDiffeomorph
  refine ⟨f.ZeroSet, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oX, u, hu.isLocalDiffeomorph, hu.injective, hoX, hu.mem_iff, fun p t => ?_, hlev, ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine iff_of_false (fun hp => ?_) ht.not_ge
      obtain ⟨q, hq⟩ := hr.ge ⟨(hu.mem_iff p t).2 ht.le, hp⟩
      exact ht.ne (congrArg Prod.snd (hu.injective hq)).symm
    · exact iff_of_true (hr.le (mem_range_self p)).2 le_rfl
    · exact iff_of_true (fun hp => ((hu.mem_iff p t).1 (subset_closure hp)).not_gt ht) ht.le
  · obtain ⟨e₁⟩ := hs.isHeegaardSplitting.nonempty_homeomorph_inter
    obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
    exact Surface.isOfType_of_homeomorph_standard
      ((hemb.toHomeomorph.trans (Homeomorph.setCongr hr)).trans (e₁.trans e₂))

/-- A doubly pointed diagram of genus zero of a knot, with a smoothly embedded surface, gives an
admissible one of genus one with one generator. -/
theorem exists_isKnotDiagramOf_genus_one (o : Manifold.Orientation (𝓡 3) M) {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [Nonempty S] {ι : S → M}
    {α β : Fin 0 → Circle → M} {w z : M} {K : Knot.Link (𝓡 3) M 1}
    (hK : Manifold3.IsKnotDiagram 0 1 H₁ H₂ α β ![w] ![z] K)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hrange : range ι = H₁ ∩ H₂) :
    ∃ (D : PointedDiagram) (z' : Fin D.k → D.Surface), D.k = 1 ∧ D.genus = 1 ∧
      D.IsKnotDiagramOf o z' K ∧ D.IsAdmissible ∧ Subsingleton D.Generator := by
  have hH := hK.isPointed.1.isHeegaardSplitting
  obtain ⟨D₁, hD₁, -, hD₁₂, hD₁K, hKD₁⟩ := hK.lower_arcs
  obtain ⟨D₂, hD₂, -, hD₂₁, hD₂K, hKD₂⟩ := hK.upper_arcs
  set F : Set M := range (D₁ 0) ∪ range (D₂ 0)
  have hKF : K.carrier ⊆ F := fun x hx => by
    rcases hH.union_eq_univ.ge (mem_univ x) with hx' | hx'
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hKD₁ ⟨hx, hx'⟩)
      exact Or.inl (Subsingleton.elim i 0 ▸ hi)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hKD₂ ⟨hx, hx'⟩)
      exact Or.inr (Subsingleton.elim i 0 ▸ hi)
  have hFc : IsClosed F := (isCompact_range (hD₁ 0).1.continuous).isClosed.union
    (isCompact_range (hD₂ 0).1.continuous).isClosed
  -- a point of the surface off the discs
  obtain ⟨a₁, ha₁, ha₁i⟩ := exists_injOn_upperEdge (hD₁ 0).1 (hD₁₂ 0)
  obtain ⟨a₂, ha₂, ha₂i⟩ := exists_injOn_upperEdge (hD₂ 0).1 (hD₂₁ 0)
  obtain ⟨p, hp⟩ := exists_notMem_union_of_injOn hemb
    ((isCompact_range (hD₁ 0).1.continuous).isClosed.inter hH.isClosed_snd) ha₁ ha₁i ha₂ ha₂i
  have hpF : ι p ∉ F := fun h => hp <| h.imp
    (fun h => ⟨h, (hrange.le (mem_range_self p)).2⟩) fun h => ⟨h, (hrange.le (mem_range_self p)).1⟩
  -- the bend
  obtain ⟨V, ψ, hB, hoff, h0⟩ := exists_isBendIn hH hι hemb hd hrange hFc hpF
  have hcl := closure_compl_snd hH
  have hs₀ : Manifold3.IsSmoothHeegaardSplitting 0 (closure H₂ᶜ) H₂ᶜᶜ := by
    rw [hcl, compl_compl]
    exact isSmoothHeegaardSplitting_of_isEmbedding hH hι hemb hd hrange
  have hs := hB.isSmoothHeegaardSplitting o hs₀
  obtain ⟨X, _, _, _, _, _, oX, C, hC, hCi, hoX, h₁, h₂, hlev, htype⟩ := hB.exists_collar o hs
  have hinter : closure V ∩ Vᶜ = frontier V := hB.closure_inter_compl
  have hcemb : Topology.IsEmbedding (level C) := (Continuous.isClosedEmbedding
    (hC.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (hCi e)).isEmbedding
  -- outside the chart nothing has changed
  have hfix₁ : ∀ x ∈ F, (x ∈ closure V ↔ x ∈ H₁) := fun x hx => by
    rw [hB.closure_iff_out fun hxs => disjoint_left.1 hoff hxs hx, hcl]
  have hfix₂ : ∀ x ∈ F, (x ∈ Vᶜ ↔ x ∈ H₂) := fun x hx => by
    rw [mem_compl_iff, hB.mem_iff_out x fun hxs => disjoint_left.1 hoff hxs hx, mem_compl_iff,
      not_not]
  have hwz : range ![w] ∪ range ![z] ⊆ K.carrier ∩ (H₁ ∩ H₂) := hK.carrier_inter.ge
  have hwF : w ∈ F ∧ w ∈ H₁ ∩ H₂ :=
    ⟨hKF (hwz (Or.inl ⟨0, rfl⟩)).1, (hwz (Or.inl ⟨0, rfl⟩)).2⟩
  have hzF : z ∈ F ∧ z ∈ H₁ ∩ H₂ :=
    ⟨hKF (hwz (Or.inr ⟨0, rfl⟩)).1, (hwz (Or.inr ⟨0, rfl⟩)).2⟩
  -- the circles
  obtain ⟨a, ha, hac⟩ := hB.exists_circle hC hCi hlev (σ := 1) (i := 1) (.inl ⟨rfl, rfl⟩)
  obtain ⟨b, hb, hbc⟩ := hB.exists_circle hC hCi hlev (σ := -1) (i := 2) (.inr ⟨rfl, rfl⟩)
  set A : Set M := ψ.symm '' range (ovalLoop 1 1)
  set B : Set M := ψ.symm '' range (ovalLoop (-1) 2)
  have hA : range (level C ∘ a) = A := by
    rw [show level C ∘ a = ψ.symm ∘ ovalLoop 1 1 from funext hac, range_comp]
  have hB' : range (level C ∘ b) = B := by
    rw [show level C ∘ b = ψ.symm ∘ ovalLoop (-1) 2 from funext hbc, range_comp]
  have : Nonempty (Fin (1 + 1 - 1)) := ⟨⟨0, by norm_num⟩⟩
  have : Subsingleton (Fin (1 + 1 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hsetA : Manifold3.circleSet (fun _ : Fin (1 + 1 - 1) => level C ∘ a) = A := by
    rw [Manifold3.circleSet, iUnion_const, hA]
  have hsetB : Manifold3.circleSet (fun _ : Fin (1 + 1 - 1) => level C ∘ b) = B := by
    rw [Manifold3.circleSet, iUnion_const, hB']
  have hsub : ∀ {s : Set Space}, ψ.symm '' s ⊆ ψ.source := fun {s} => by
    rintro _ ⟨q, -, rfl⟩
    exact ψ.map_target (hB.mem_target q)
  have hoffC : ∀ x ∈ F, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => disjoint_left.1 hoff (hsub h) hx, fun h => disjoint_left.1 hoff (hsub h) hx⟩
  -- the complements of the circles are connected
  have : ConnectedSpace S := by
    have h := hH.isConnected_inter
    rw [← hrange, ← image_univ] at h
    exact connectedSpace_iff_univ.2
      ⟨univ_nonempty, hemb.toIsInducing.isPreconnected_image.1 h.isPreconnected⟩
  have : T2Space S := hemb.t2Space
  obtain ⟨p₀, hp₀⟩ := hrange.ge h0
  have hconn : IsPreconnected (frontier H₂ᶜ \ {ψ.symm 0}) := by
    rw [frontier_compl_snd hH, ← hrange, ← hp₀]
    exact isPreconnected_range_sdiff_singleton hemb p₀
  have hAB : IsPreconnected (frontier V \ (A ∪ B)) := by
    rw [← image_union, ovals_eq]
    exact hB.isPreconnected_frontier_sdiff_ovals hconn
  have hcompl : ∀ s : Set Space, s ⊆ ovals → ∀ x ∈ (closure V ∩ Vᶜ) \ ψ.symm '' s,
      ∀ v ∈ F, v ∈ H₁ ∩ H₂ →
      v ∈ connectedComponentIn ((closure V ∩ Vᶜ) \ ψ.symm '' s) x := fun s hs x hx v hvF hv => by
    rw [hinter] at hx ⊢
    rw [(hB.isPreconnected_frontier_sdiff hconn hs).connectedComponentIn hx]
    exact ⟨hinter ▸ ⟨(hfix₁ v hvF).2 hv.1, (hfix₂ v hvF).2 hv.2⟩,
      fun h => disjoint_left.1 hoff (hsub h) hvF⟩
  have hpointed : ∀ v : M, v ∈ F → v ∈ H₁ ∩ H₂ →
      Manifold3.IsPointedHeegaardDiagram 1 1 (closure V) Vᶜ
        (fun _ : Fin (1 + 1 - 1) => level C ∘ a) (fun _ => level C ∘ b) ![v] := by
    intro v hvF hv
    refine ⟨hs.isHeegaardSplitting, fun _ => hcemb.comp ha.isEmbedding,
      fun _ => hcemb.comp hb.isEmbedding,
      fun _ => by rw [hinter, ← hlev]; exact range_comp_subset_range _ _,
      fun _ => by rw [hinter, ← hlev]; exact range_comp_subset_range _ _,
      fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
      fun _ => ?_, fun _ => ?_, ?_, one_pos, injective_of_subsingleton _, fun i => ?_, ?_, ?_⟩
    · obtain ⟨G, hG, hGV, hG', hGc⟩ := hB.exists_lower_disc
      exact ⟨G, hG, hGV, hG', fun ζ u e => (hGc ζ u e).trans (hac u).symm⟩
    · obtain ⟨G, hG, hGV, hG', hGc⟩ := hB.exists_upper_disc
      exact ⟨G, hG, hGV, hG', fun ζ u e => (hGc ζ u e).trans (hbc u).symm⟩
    · rw [hsetA, hsetB, ← hA, ← hB', hinter, ← hlev, range_comp, range_comp,
        ← image_inter hcemb.injective]
      rintro _ ⟨x, ⟨⟨s, rfl⟩, t, ht⟩, rfl⟩
      obtain ⟨c, -, hxc, hc0, hca, hcb⟩ :=
        hB.exists_axes_chart hC hCi hlev ha hb hac hbc ht.symm
      exact exists_isCrossingChart_of_axes hcemb hxc hc0 hca hcb
    · rw [Matrix.cons_val_fin_one, hsetA, hsetB]
      exact ⟨⟨(hfix₁ v hvF).2 hv.1, (hfix₂ v hvF).2 hv.2⟩,
        fun h => h.elim (hoffC v hvF).1 (hoffC v hvF).2⟩
    · intro x hx
      rw [hsetA] at hx ⊢
      exact ⟨0, hcompl _ (subset_union_left.trans ovals_eq.le) x hx v hvF hv,
        fun _ _ => Subsingleton.elim _ _⟩
    · intro x hx
      rw [hsetB] at hx ⊢
      exact ⟨0, hcompl _ (subset_union_right.trans ovals_eq.le) x hx v hvF hv,
        fun _ _ => Subsingleton.elim _ _⟩
  -- the knot is unchanged
  have hKnot : Manifold3.IsKnotDiagram 1 1 (closure V) Vᶜ
      (fun _ : Fin (1 + 1 - 1) => level C ∘ a) (fun _ => level C ∘ b) ![w] ![z] K := by
    refine ⟨⟨hpointed w hwF.1 hwF.2, hpointed z hzF.1 hzF.2⟩, fun i => ?_,
      hK.disjoint_basepoints, ?_, ?_, ?_⟩
    · obtain ⟨s, t, ε, hε, hs', ht', hu⟩ := hK.crosses i
      have hmem : ∀ u : ℝ, K 0 u ∈ F := fun u => hKF (mem_iUnion.2 ⟨0, u, rfl⟩)
      refine ⟨s, t, ε, hε, hs', ht', fun u hu' => ?_⟩
      rw [hfix₁ _ (hmem (s + u)), hfix₂ _ (hmem (s - u)), hfix₁ _ (hmem (t - u)),
        hfix₂ _ (hmem (t + u))]
      exact hu u hu'
    · rw [← hK.carrier_inter]
      ext x
      simp only [mem_inter_iff]
      exact and_congr_right fun hx => and_congr (hfix₁ x (hKF hx)) (hfix₂ x (hKF hx))
    · refine ⟨D₁, fun i => ⟨(hD₁ i).1, fun x hx => ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h, fun i x => ?_, hD₁K,
        fun x hx => hKD₁ ⟨hx.1, (hfix₁ x (hKF hx.1)).1 hx.2⟩⟩
      all_goals obtain rfl : i = 0 := Subsingleton.elim _ _
      · rw [hsetA]
        exact ⟨(hfix₁ x (Or.inl hx)).2 ((hD₁ 0).2 hx).1, (hoffC x (Or.inl hx)).1⟩
      · rw [hfix₂ _ (Or.inl (mem_range_self x)), hD₁₂]
    · refine ⟨D₂, fun i => ⟨(hD₂ i).1, fun x hx => ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h, fun i x => ?_, hD₂K,
        fun x hx => hKD₂ ⟨hx.1, (hfix₂ x (hKF hx.1)).1 hx.2⟩⟩
      all_goals obtain rfl : i = 0 := Subsingleton.elim _ _
      · rw [hsetB]
        exact ⟨(hfix₂ x (Or.inr hx)).2 ((hD₂ 0).2 hx).1, (hoffC x (Or.inr hx)).2⟩
      · rw [hfix₁ _ (Or.inr (mem_range_self x)), hD₂₁]
  -- the smooth diagram
  obtain ⟨w', hw⟩ : w ∈ range (level C) :=
    hlev.ge (hinter ▸ ⟨(hfix₁ w hwF.1).2 hwF.2.1, (hfix₂ w hwF.1).2 hwF.2.2⟩)
  obtain ⟨z', hz⟩ : z ∈ range (level C) :=
    hlev.ge (hinter ▸ ⟨(hfix₁ z hzF.1).2 hzF.2.1, (hfix₂ z hzF.1).2 hzF.2.2⟩)
  have hw' : level C ∘ ![w'] = ![w] := funext fun i => by
    simp [hw, Subsingleton.elim i 0]
  have hz' : level C ∘ ![z'] = ![z] := funext fun i => by
    simp [hz, Subsingleton.elim i 0]
  have hsd : IsSmoothDiagram o 1 1 oX C (closure V) Vᶜ (fun _ => a) (fun _ => b) ![w'] :=
    ⟨htype, hC, hCi, hoX, h₁, h₂, by rw [hlev, hinter], fun _ => ha, fun _ => hb,
      fun _ _ s t e => hB.exists_axes_chart hC hCi hlev ha hb hac hbc e,
      hw'.symm ▸ hpointed w hwF.1 hwF.2⟩
  obtain ⟨S', _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure hsd.isOfType oX (finite_empty (α := X))
  have hadm : Manifold3.IsAdmissibleDiagram (closure V ∩ Vᶜ)
      (fun _ : Fin (1 + 1 - 1) => level C ∘ a) (fun _ => level C ∘ b) (range ![w]) := by
    refine Manifold3.isAdmissibleDiagram_of_forall_not_disjoint fun x hx => ?_
    rw [hsetA, hsetB, hinter] at hx ⊢
    rw [hAB.connectedComponentIn hx, not_disjoint_iff]
    exact ⟨w, ⟨hinter ▸ ⟨(hfix₁ w hwF.1).2 hwF.2.1, (hfix₂ w hwF.1).2 hwF.2.2⟩,
      fun h => h.elim (hoffC w hwF.1).1 (hoffC w hwF.1).2⟩, 0, rfl⟩
  refine ⟨hsd.toPointedDiagram hoS hΦ one_pos, Φ.symm ∘ ![z'], rfl, rfl,
    hsd.isKnotDiagramOf hoS hΦ one_pos (by rw [hw', hz']; exact hKnot),
    hsd.isAdmissible hoS hΦ one_pos (by rw [hw']; exact hadm), ⟨?_⟩⟩
  -- one generator
  have : Subsingleton (Fin (hsd.toPointedDiagram hoS hΦ one_pos).d) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have key : ∀ x : (hsd.toPointedDiagram hoS hΦ one_pos).Generator,
      x.1 = SymmetricProductSpace.mk fun _ => Φ.symm (a (-1)) := by
    rintro ⟨x, ⟨P, hP, rfl⟩, Q, hQ, hPQ⟩
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P Q).1 hPQ.symm
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    obtain ⟨s, hs'⟩ := hP k
    obtain ⟨t, ht'⟩ := hQ k
    rw [hσ, comp_apply, Subsingleton.elim (σ k) k, ← hs'] at ht'
    have he : ovalLoop (-1) 2 t = ovalLoop 1 1 s :=
      hB.injective_symm (by rw [← hac, ← hbc]; exact congrArg (level C) (Φ.symm.injective ht'))
    have h0 : ovalLoop 1 1 s = 0 := inter_ovalLoop.le ⟨⟨s, rfl⟩, t, he⟩
    rw [← hs']
    exact congrArg (Φ.symm ∘ a) (injective_ovalLoop (σ := 1) (i := 1) (by norm_num) (by decide)
      (h0.trans (ovalLoop_neg_one _ _).symm))
  exact fun x y => Subtype.ext ((key x).trans (key y).symm)

/-- A diagram without circles of a knot of the three-sphere gives an admissible doubly pointed
diagram of genus one of the knot with one generator. -/
theorem exists_isKnotDiagramOf_genus_one_of_isDiagramOf {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {a b : Fin 0 → Set S} {w z : S}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : HeegaardFloer.IsKnotFilteredComplex.IsDiagramOf a b w z K) :
    ∃ (D : PointedDiagram) (z' : Fin D.k → D.Surface), D.k = 1 ∧ D.genus = 1 ∧
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K ∧ D.IsAdmissible ∧
        Subsingleton D.Generator := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  obtain ⟨H₁, H₂, α, β, ι, hK, hι, -⟩ := h
  exact exists_isKnotDiagramOf_genus_one _ hK hι.complexStructure.contMDiff
    hι.complexStructure.isEmbedding hι.complexStructure.injective_mfderiv
    hι.complexStructure.range_eq

end FloerAnalysis.Grid

end
