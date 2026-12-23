/-
A knot of a diagram made straight at the Heegaard surface.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.Knot.Circle

/-!
# A straight knot of a diagram

The two handlebodies of a knot diagram are the closed sides of a node, and a move of the knot near
its basepoints makes it a line of the collar of the middle surface at each of them.  The moved
knot has the same diagram.

## Main results

* `FloerAnalysis.MOV.IsEndMove.isKnotDiagram`: a move off the circles keeps a diagram.
* `FloerAnalysis.MOV.exists_straightDiagram_of_node`: the straight knot for a given node.
* `FloerAnalysis.MOV.exists_straightDiagram_within`, `FloerAnalysis.MOV.exists_straightDiagram`:
  the node and the straight knot.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {g k : ℕ} {H₁ H₂ O : Set M.carrier}
  {α β : Fin (g + k - 1) → Circle → M.carrier} {w z : Fin k → M.carrier}
  {Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier} {T : M.carrier ≃ₜ M.carrier}

/-- A move of a knot keeps its diagrams. -/
theorem IsEndMove.isKnotDiagram {K K' : Knot.Link (𝓡 3) M.carrier 1}
    (h : IsEndMove H₁ H₂ O (K 0) Φ T) (hK' : ∀ t, K' 0 t = Φ (K 0 t))
    (hK : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K' := by
  have he : ∀ t, K' 0 t = T (K 0 t) := fun t => (hK' t).trans (h.eq_on t).symm
  have hcar : K'.carrier = T '' K.carrier := by
    ext x
    simp [Knot.Link.carrier, Fin.exists_fin_one, he]
  have hsurf : ∀ x, T x ∈ H₁ ∩ H₂ ↔ x ∈ H₁ ∩ H₂ := fun x =>
    and_congr (h.mem_fst x) (h.mem_snd x)
  have hfix : ∀ x, T x ∈ H₁ ∩ H₂ → T x = x := fun x hx => h.fix x ((hsurf x).1 hx)
  -- the arcs of one handlebody
  have harc : ∀ (H H' C : Set M.carrier), (∀ x, T x ∈ H ↔ x ∈ H) → (∀ x, T x ∈ H' ↔ x ∈ H') →
      C ⊆ H₁ ∩ H₂ → (∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M.carrier,
        (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ H \ C) ∧
        (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ H' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1),
          D i x ∈ K.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        K.carrier ∩ H ⊆ ⋃ i, range (D i)) →
      ∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M.carrier,
        (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ H \ C) ∧
        (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ H' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
        (∀ i (x : Metric.closedBall (0 : ℂ) 1),
          D i x ∈ K'.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
        K'.carrier ∩ H ⊆ ⋃ i, range (D i) := by
    rintro H H' C hH hH' hC ⟨D, hD, hdis, hside, hKD, hsub⟩
    refine ⟨fun i => T ∘ D i, fun i => ⟨T.isEmbedding.comp (hD i).1, ?_⟩, fun i j hij => ?_,
      fun i x => (hH' _).trans (hside i x), fun i x => ?_, ?_⟩
    · rintro - ⟨x, rfl⟩
      obtain ⟨h1, h2⟩ := (hD i).2 (mem_range_self x)
      exact ⟨(hH _).2 h1, fun hx => h2 (hfix _ (hC hx) ▸ hx)⟩
    · show Disjoint (range (T ∘ D i)) (range (T ∘ D j))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff T.injective).2 (hdis hij)
    · rw [hcar]
      exact T.injective.mem_set_image.trans (hKD i x)
    · rw [hcar]
      rintro - ⟨⟨x, hx, rfl⟩, hxH⟩
      obtain ⟨i, y, hy⟩ := mem_iUnion.1 (hsub ⟨hx, (hH x).1 hxH⟩)
      exact mem_iUnion.2 ⟨i, y, congrArg T hy⟩
  refine ⟨hK.isPointed, fun i => ?_, hK.disjoint_basepoints, ?_,
    harc H₁ H₂ _ h.mem_fst h.mem_snd (iUnion_subset hK.isPointed.1.lower_subset) hK.lower_arcs,
    harc H₂ H₁ _ h.mem_snd h.mem_fst (iUnion_subset hK.isPointed.1.upper_subset) hK.upper_arcs⟩
  · obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := hK.crosses i
    refine ⟨s, t, ε, hε, ?_, ?_, fun v hv => ?_⟩
    · rw [he, hs]
      exact h.fix _ (hK.isPointed.1.basepoint_mem i).1
    · rw [he, ht]
      exact h.fix _ (hK.isPointed.2.basepoint_mem i).1
    · simpa only [he, h.mem_fst, h.mem_snd] using hu v hv
  · rw [hcar, ← hK.carrier_inter]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hy'⟩
      rw [hfix y hy']
      exact ⟨hy, (hsurf y).1 hy'⟩
    · exact fun hx => ⟨⟨x, hx.1, h.fix x hx.2⟩, hx.2⟩

/-- A knot with a diagram whose handlebodies are the sides of a node becomes a line of the collar at
each basepoint, with the same diagram, by a move off the circles in a given open set about the
basepoints. -/
theorem exists_straightDiagram_of_node (N : SplittingNode M)
    (hN₁ : closure N.middle.lowSide = H₁) (hN₂ : N.middle.lowSideᶜ = H₂)
    {K : Knot.Link (𝓡 3) M.carrier 1} (hK : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K)
    (hO : IsOpen O) (hpts : range w ∪ range z ⊆ O) :
    ∃ (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier) (T : M.carrier ≃ₜ M.carrier)
      (K' : Knot.Link (𝓡 3) M.carrier 1),
      IsEndMove H₁ H₂ ((Manifold3.circleSet α ∪ Manifold3.circleSet β)ᶜ ∩ O) (K 0) Φ T ∧
      (∀ t, K' 0 t = Φ (K 0 t)) ∧ Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K' ∧
      ∀ p, N.middle.collar (p, 0) ∈ range (K' 0) →
        IsStraightAt N.middle.collar (range (K' 0)) p := by
  set u := N.middle.collar with hu
  have hm₁ : ∀ q t, u (q, t) ∈ H₁ ↔ t ≤ 0 := fun q t => by
    rw [← hN₁]; exact Bridge.collar_mem_closure_lowSide_iff _ q t
  have hm₂ : ∀ q t, u (q, t) ∈ H₂ ↔ 0 ≤ t := fun q t => by
    rw [← hN₂, mem_compl_iff, Bridge.collar_mem_lowSide_iff, not_lt]
  have hC : IsOpen (Manifold3.circleSet α ∪ Manifold3.circleSet β)ᶜ :=
    ((isCompact_iUnion fun i =>
      isCompact_range (hK.isPointed.1.lower_isEmbedding i).continuous).union
      (isCompact_iUnion fun i =>
        isCompact_range (hK.isPointed.1.upper_isEmbedding i).continuous)).isClosed.isOpen_compl
  have hinj : Injective fun q => u (q, (0 : ℝ)) := fun a b hab =>
    (Prod.ext_iff.1 (N.middle.injective hab)).1
  set P := (fun q => u (q, (0 : ℝ))) ⁻¹' (range w ∪ range z) with hP
  have hpass : ∀ q ∈ P, ∃ θ σ, K 0 θ = u (q, 0) ∧ PassesAt H₁ H₂ (K 0) θ σ := by
    rintro q (⟨i, hi⟩ | ⟨i, hi⟩) <;> obtain ⟨s, t, ε, hε, hs, ht, hv⟩ := hK.crosses i
    · refine ⟨s, 1, hs.trans hi, Or.inl rfl, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with v hv'
      rw [one_mul]
      exact ⟨(hv v hv').2.1, (hv v hv').1⟩
    · refine ⟨t, -1, ht.trans hi, Or.inr rfl, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hε] with v hv'
      rw [show t + -1 * v = t - v by ring, show t - -1 * v = t + v by ring]
      exact ⟨(hv v hv').2.2.1, (hv v hv').2.2.2⟩
  have hPO : ∀ q ∈ P, u (q, 0) ∈ (Manifold3.circleSet α ∪ Manifold3.circleSet β)ᶜ ∩ O :=
    fun q hq => ⟨by
      rcases hq with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [show u (q, 0) = _ from hi.symm]
      exacts [(hK.isPointed.1.basepoint_mem i).2, (hK.isPointed.2.basepoint_mem i).2], hpts hq⟩
  obtain ⟨Φ, T, hmove, hst⟩ := exists_straightEnds N.middle.isLocalDiffeomorph N.middle.injective
    hm₁ hm₂ K (((finite_range _).union (finite_range _)).preimage hinj.injOn) hpass (hC.inter hO)
    hPO
  let K' : Knot.Link (𝓡 3) M.carrier 1 := K.map Φ Φ.contMDiff Φ.injective fun x =>
    ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hdia := hmove.isKnotDiagram (K' := K') (fun t => rfl) hK
  refine ⟨Φ, T, K', hmove, fun t => rfl, hdia, fun q hq => hst q ?_⟩
  obtain ⟨s, hs⟩ := hq
  exact hdia.carrier_inter.le
    ⟨mem_iUnion.2 ⟨0, s, hs⟩, (hm₁ q 0).2 le_rfl, (hm₂ q 0).2 le_rfl⟩

/-- The handlebodies of a diagram of a knot are the sides of a node, and a move of the knot off the
circles, in a given open set about the basepoints, makes it a line of the collar at each basepoint,
with the same diagram. -/
theorem exists_straightDiagram_within [ConnectedSpace M.carrier] {D : PointedDiagram}
    {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) M.carrier 1} {ι : D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hK : Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K)
    {O : Set M.carrier} (hO : IsOpen O) (hpts : range (ι ∘ D.w) ∪ range (ι ∘ z) ⊆ O) :
    ∃ (N : SplittingNode M) (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
      (T : M.carrier ≃ₜ M.carrier) (K' : Knot.Link (𝓡 3) M.carrier 1),
      closure N.middle.lowSide = H₁ ∧ N.middle.lowSideᶜ = H₂ ∧
      IsEndMove H₁ H₂
        ((Manifold3.circleSet (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i)) ∪
          Manifold3.circleSet (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)))ᶜ ∩ O)
        (K 0) Φ T ∧
      (∀ t, K' 0 t = Φ (K 0 t)) ∧
      Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K' ∧
      ∀ p, N.middle.collar (p, 0) ∈ range (K' 0) →
        IsStraightAt N.middle.collar (range (K' 0)) p := by
  have h := hD.complexStructure
  obtain ⟨N, -, hN₁, hN₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding h.isHeegaardSplitting h.contMDiff h.isEmbedding
      h.injective_mfderiv h.range_eq)
  obtain ⟨Φ, T, K', hrest⟩ := exists_straightDiagram_of_node N hN₁ hN₂ hK hO hpts
  exact ⟨N, Φ, T, K', hN₁, hN₂, hrest⟩

/-- The handlebodies of a diagram of a knot are the sides of a node, and a move of the knot off the
circles makes it a line of the collar at each basepoint, with the same diagram. -/
theorem exists_straightDiagram [ConnectedSpace M.carrier] {D : PointedDiagram}
    {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) M.carrier 1} {ι : D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hK : Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K) :
    ∃ (N : SplittingNode M) (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
      (T : M.carrier ≃ₜ M.carrier) (K' : Knot.Link (𝓡 3) M.carrier 1),
      closure N.middle.lowSide = H₁ ∧ N.middle.lowSideᶜ = H₂ ∧
      IsEndMove H₁ H₂
        (Manifold3.circleSet (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i)) ∪
          Manifold3.circleSet (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)))ᶜ
        (K 0) Φ T ∧
      (∀ t, K' 0 t = Φ (K 0 t)) ∧
      Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
        (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
        (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K' ∧
      ∀ p, N.middle.collar (p, 0) ∈ range (K' 0) →
        IsStraightAt N.middle.collar (range (K' 0)) p := by
  obtain ⟨N, Φ, T, K', h₁, h₂, hmove, hrest⟩ :=
    exists_straightDiagram_within hD hK isOpen_univ (subset_univ _)
  exact ⟨N, Φ, T, K', h₁, h₂, hmove.mono inter_subset_left, hrest⟩

end FloerAnalysis.MOV

end
