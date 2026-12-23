/-
Two knots with the same Heegaard diagram are isotopic.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.CommonCharts
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramSide

/-!
# A diagram determines its knot

A Heegaard diagram with two basepoints on a given splitting is the diagram of only one knot, up to
isotopy.  In each handlebody the arcs of two such knots run parallel to arcs of the surface off the
circles, from one basepoint to the other.  The surface cut along the circles is a sphere with
holes, which bound discs off the first knot, so the two arcs of the surface are homotopic off this
knot, and the two arcs in the handlebody are parallel to one arc of the surface.

## Main results

* `FloerAnalysis.MOV.exists_isotopic_of_isKnotDiagram`.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon BorderedFloer.Gluing

variable {M : ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [CompactSpace S]
  [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {A B : Set M.carrier} {u : S × ℝ → M.carrier} {g n : ℕ} {α : Fin n → Circle → M.carrier}
  {K K' : Knot.Link (𝓡 3) M.carrier 1} {D D' : closedBall (0 : ℂ) 1 → M.carrier}

/-- The arcs of two straight knots in a handlebody are isotopic in its interior, if they are
parallel to arcs of the surface off circles which bound discs off the first knot, with the same
ends. -/
theorem exists_isotopy_arcs (hu : Bridge.IsSideBicollar A u) (hAB : frontier A = A ∩ B)
    (σ : Fin g ≃ Fin n) (Φ : A ≃ₜ Manifold3.handlebody g)
    (hΦ : ∀ x : A, (x : M.carrier) ∈ B ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    (hα : ∀ i, IsEmbedding (α i)) (hαF : ∀ i, range (α i) ⊆ A ∩ B)
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hk : IsConnected ((A ∩ B) \ Manifold3.circleSet α))
    (hdisc : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ range (K 0) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (v : Circle), (ζ : ℂ) = v → F ζ = α i v)
    (hD : IsArcDisc A B (Manifold3.circleSet α) (range (K 0)) D)
    (hD' : IsArcDisc A B (Manifold3.circleSet α) (range (K' 0)) D')
    (hKK' : range (K 0) ∩ (A ∩ B) = range (K' 0) ∩ (A ∩ B))
    (hst : ∀ p, u (p, 0) ∈ range (K 0) → IsStraightAt u (range (K 0)) p)
    (hst' : ∀ p, u (p, 0) ∈ range (K' 0) → IsStraightAt u (range (K' 0)) p) :
    ∃ Ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, Manifold.IsSmoothlyIsotopicRefl Ψ ∧
      (∀ x ∉ interior A, Ψ x = x) ∧ Ψ '' (range (K 0) ∩ A) = range (K' 0) ∩ A := by
  have hb : ∀ i, BoundsOff A (range (K 0)) (range (α i)) := fun i => by
    obtain ⟨F, hF, hFα⟩ := hdisc i
    exact ⟨α i, F, hα i, rfl, hF, hFα⟩
  have hfr : ∀ {R : Set M.carrier} {D : closedBall (0 : ℂ) 1 → M.carrier},
      IsArcDisc A B (Manifold3.circleSet α) R D →
      IsArcDisc A (frontier A) (⋃ i, range (α i)) R D := fun {R D} h =>
    ⟨h.isEmbedding, h.range_subset, fun x => by
      rw [hAB, mem_inter_iff, and_iff_right (h.range_subset (mem_range_self x)).1,
        h.mem_surface_iff], h.mem_knot_iff, h.inter_subset⟩
  obtain ⟨G, d, hcut⟩ := exists_isBallCut_of_loops (U := A) (F := frontier A)
    (c := fun i => range (α i)) hu.isClosed.frontier_subset Φ
    (fun x => by rw [hAB, mem_inter_iff, and_iff_right x.2, hΦ]) σ (fun i => by
      obtain ⟨F, hF, hFα⟩ := hdisc i
      have hαA : ∀ v, α i v ∈ A := fun v => (hαF i (mem_range_self v)).1
      exact ⟨⟨fun v => ⟨α i v, hαA v⟩, (hα i).continuous.subtype_mk _⟩,
        (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
          ⟨⟨fun ζ => ⟨F ζ, (hF (mem_range_self ζ)).1⟩, F.continuous.subtype_mk _⟩,
            fun v => Subtype.ext (hFα _ v rfl)⟩,
        fun v w h => (hα i).injective (congrArg Subtype.val h),
        fun v => hAB ▸ hαF i (mem_range_self v), rfl⟩) hd (by rw [hAB]; exact hk)
  obtain ⟨σ', η, η', ψ, ψ', hN, hN'⟩ := exists_commonCharts hu hcut
    (fun i => (isCompact_range (hα i).continuous).isClosed) hb (hfr hD) (hfr hD')
    (by rw [hAB]; exact hKK') hst hst'
  obtain ⟨Ψ, L, hΨ, h0, -, hL, -, hout, him⟩ := hN.exists_isotopy hN'
  exact ⟨Ψ 1, .of_family hΨ h0 fun _ => rfl, fun x hx => hout 1 x fun h => hx (hL h), him⟩

variable {H₁ H₂ : Set M.carrier} {α β : Fin (g + 1 - 1) → Circle → M.carrier}
  {w z : Fin 1 → M.carrier}

/-- An open part of a surface, all of whose components hold the one basepoint, is connected. -/
private theorem isConnected_of_component {X : Type*} [TopologicalSpace X] {U : Set X}
    {w : Fin 1 → X} (hw : w 0 ∈ U) (h : ∀ x ∈ U, ∃! i, w i ∈ connectedComponentIn U x) : IsConnected U :=
  ⟨⟨_, hw⟩, isPreconnected_of_forall (w 0) fun x hx => by
    obtain ⟨i, hi, -⟩ := h x hx
    obtain rfl := Subsingleton.elim i 0
    exact ⟨_, connectedComponentIn_subset _ _, hi, mem_connectedComponentIn hx,
      isPreconnected_connectedComponentIn⟩⟩

/-- Two straight knots with the same diagram are isotopic. -/
theorem exists_isotopic_of_straight (N : SplittingNode M) (h₁ : closure N.middle.lowSide = H₁)
    (h₂ : N.middle.lowSideᶜ = H₂) (hK : Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z K)
    (hK' : Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z K')
    (hst : ∀ p, N.middle.collar (p, 0) ∈ range (K 0) →
      IsStraightAt N.middle.collar (range (K 0)) p)
    (hst' : ∀ p, N.middle.collar (p, 0) ∈ range (K' 0) →
      IsStraightAt N.middle.collar (range (K' 0)) p) :
    ∃ Ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, Manifold.IsSmoothlyIsotopicRefl Ψ ∧
      Ψ '' range (K 0) = range (K' 0) := by
  obtain ⟨hf₁, hf₂⟩ := frontier_sides N.middle h₁ h₂
  have hp := hK.isPointed.1
  obtain ⟨Φ₁, hΦ₁⟩ := hp.isHeegaardSplitting.exists_homeomorph_fst
  obtain ⟨Φ₂, hΦ₂⟩ := hp.isHeegaardSplitting.exists_homeomorph_snd
  have hKK' : range (K 0) ∩ (H₁ ∩ H₂) = range (K' 0) ∩ (H₁ ∩ H₂) := by
    rw [← K.carrier_eq_range, ← K'.carrier_eq_range, hK.carrier_inter, hK'.carrier_inter]
  have hdisc : ∀ {L : Knot.Link (𝓡 3) M.carrier 1},
      Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z L → ∃ D₁ D₂,
        IsArcDisc H₁ H₂ (Manifold3.circleSet α) (range (L 0)) D₁ ∧
          IsArcDisc H₂ H₁ (Manifold3.circleSet β) (range (L 0)) D₂ := fun {L} hL => by
    obtain ⟨D₁, hD₁, -, hs₁, hk₁, hc₁⟩ := hL.lower_arcs
    obtain ⟨D₂, hD₂, -, hs₂, hk₂, hc₂⟩ := hL.upper_arcs
    rw [L.carrier_eq_range] at hk₁ hc₁ hk₂ hc₂
    exact ⟨D₁ 0, D₂ 0, ⟨(hD₁ 0).1, (hD₁ 0).2, hs₁ 0, hk₁ 0, hc₁.trans (iUnion_subset fun i =>
      (congrArg (fun i => range (D₁ i)) (Subsingleton.elim i 0)).le)⟩, (hD₂ 0).1, (hD₂ 0).2, hs₂ 0,
      hk₂ 0, hc₂.trans (iUnion_subset fun i =>
        (congrArg (fun i => range (D₂ i)) (Subsingleton.elim i 0)).le)⟩
  obtain ⟨D₁, D₂, hD₁, hD₂⟩ := hdisc hK
  obtain ⟨D₁', D₂', hD₁', hD₂'⟩ := hdisc hK'
  obtain ⟨hlow, hupp⟩ := exists_discs_of_straight N h₁ h₂ hK hst
  rw [K.range_toCircle] at hlow hupp
  have hw := hp.basepoint_mem 0
  obtain ⟨Ψ₁, hΨ₁, hid₁, him₁⟩ := exists_isotopy_arcs
    (h₁ ▸ Bridge.isSideBicollar_closure_lowSide N.middle) hf₁ (finCongr (by simp)) Φ₁ hΦ₁
    hp.lower_isEmbedding hp.lower_subset hp.lower_disjoint
    (isConnected_of_component ⟨hw.1, fun h => hw.2 (.inl h)⟩ hp.lower_component) hlow hD₁ hD₁' hKK'
    hst hst'
  obtain ⟨Ψ₂, hΨ₂, hid₂, him₂⟩ := exists_isotopy_arcs
    (h₂ ▸ Bridge.isSideBicollar_compl_lowSide N.middle) (hf₂.trans (inter_comm _ _))
    (finCongr (by simp)) Φ₂ hΦ₂ hp.upper_isEmbedding
    (fun i => (hp.upper_subset i).trans (inter_comm _ _).le) hp.upper_disjoint
    (by
      rw [inter_comm]
      exact isConnected_of_component ⟨hw.1, fun h => hw.2 (.inr h)⟩ hp.upper_component)
    hupp hD₂ hD₂'
    (by rw [inter_comm H₂]; exact hKK')
    (fun p hp' => (hst p (by simpa using hp')).reverse)
    (fun p hp' => (hst' p (by simpa using hp')).reverse)
  have hout₁ : ∀ x ∈ H₂, Ψ₁ x = x := fun x hx => hid₁ x fun h => by
    rw [← self_sdiff_frontier, hf₁] at h
    exact h.2 ⟨h.1, hx⟩
  have hout₂ : ∀ x ∈ H₁, Ψ₂ x = x := fun x hx => hid₂ x fun h => by
    rw [← self_sdiff_frontier, hf₂] at h
    exact h.2 ⟨hx, h.1⟩
  have hsplit : ∀ R : Set M.carrier, R = R ∩ H₁ ∪ R ∩ H₂ := fun R => by
    rw [← inter_union_distrib_left, hp.isHeegaardSplitting.union_eq_univ, inter_univ]
  refine ⟨Ψ₁.trans Ψ₂, hΨ₁.trans hΨ₂, ?_⟩
  rw [show ⇑(Ψ₁.trans Ψ₂) = Ψ₂ ∘ Ψ₁ from rfl, image_comp, hsplit (range (K 0)), image_union, him₁,
    image_congr (g := id) (fun x hx => hout₁ x hx.2), image_id, image_union, him₂,
    image_congr (g := id) (fun x hx => hout₂ x hx.2), image_id, ← hsplit]

/-- **A diagram determines its knot.** Two knots with the same diagram, with two basepoints on a
smooth Heegaard splitting, are isotopic. -/
theorem exists_isotopic_of_isKnotDiagram (hs : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hK : Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z K)
    (hK' : Manifold3.IsKnotDiagram g 1 H₁ H₂ α β w z K') :
    ∃ Ψ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier, Manifold.IsSmoothlyIsotopicRefl Ψ ∧
      Ψ '' range (K 0) = range (K' 0) := by
  have := hK.isPointed.1.isHeegaardSplitting.connectedSpace
  obtain ⟨N, -, h₁, h₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting hs
  obtain ⟨Φ, T, L, hΦ, hL, hLd, hst⟩ :=
    exists_straightDiagram_of_node N h₁ h₂ hK isOpen_univ (subset_univ _)
  obtain ⟨Φ', T', L', hΦ', hL', hLd', hst'⟩ :=
    exists_straightDiagram_of_node N h₁ h₂ hK' isOpen_univ (subset_univ _)
  obtain ⟨Ψ, hΨ, him⟩ := exists_isotopic_of_straight N h₁ h₂ hLd hLd' hst hst'
  have hi : Manifold.IsSmoothlyIsotopicRefl Φ := by
    obtain ⟨φ, hφ, h0, rfl, -⟩ := hΦ.isotopic
    exact .of_family hφ h0 fun _ => rfl
  have hi' : Manifold.IsSmoothlyIsotopicRefl Φ' := by
    obtain ⟨φ, hφ, h0, rfl, -⟩ := hΦ'.isotopic
    exact .of_family hφ h0 fun _ => rfl
  refine ⟨(Φ.trans Ψ).trans Φ'.symm, (hi.trans hΨ).trans hi'.symm, ?_⟩
  rw [show ⇑((Φ.trans Ψ).trans Φ'.symm) = Φ'.symm ∘ Ψ ∘ Φ from rfl, image_comp, image_comp,
    ← range_comp, show Φ ∘ K 0 = L 0 from funext fun t => (hL t).symm, him,
    show L' 0 = Φ' ∘ K' 0 from funext hL', range_comp, ← image_comp,
    show Φ'.symm ∘ Φ' = id from funext Φ'.symm_apply_apply, image_id]

end FloerAnalysis.MOV
end
