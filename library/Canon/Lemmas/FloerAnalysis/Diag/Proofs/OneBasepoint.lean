/-
Smooth diagrams with one basepoint from their circles.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Smooth diagrams with one basepoint

On a collared surface between the two handlebodies of a splitting of genus `g`, two families of
`g` disjoint smooth circles that do not separate, bound continuous discs on their sides and cross
only as the axes of charts, with a point off all of them, are a smooth diagram with one
basepoint.

## Main results

* `FloerAnalysis.Diag.isSmoothDiagram_one`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {M : Type*} [TopologicalSpace M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Near a point of one of finitely many disjoint circles their union is that circle. -/
private theorem eventually_mem_range_iff {ι : Type*} [Finite ι] {a : ι → Circle → X}
    (ha : ∀ i, Continuous (a i)) (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (i : ι) (s : Circle) : ∀ᶠ z in 𝓝 (a i s), z ∈ range (a i) ↔ z ∈ ⋃ j, range (a j) := by
  have h : ∀ᶠ z in 𝓝 (a i s), ∀ j, j ≠ i → z ∉ range (a j) := eventually_all.2 fun j => by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · exact Eventually.mono ((isCompact_range (ha j)).isClosed.isOpen_compl.mem_nhds
        (show a i s ∈ (range (a j))ᶜ from fun h => disjoint_left.1 (hd hj) h (mem_range_self s)))
        fun z hz _ => hz
  filter_upwards [h] with z hz
  refine ⟨fun h => mem_iUnion_of_mem i h, fun hu => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hu
  by_contra hi
  exact hz j (fun e => hi (e ▸ hj)) hj

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Two sets which are, near a point, the axes of a chart of an embedded surface have a crossing
chart there on the image of the surface. -/
theorem exists_isCrossingChart_of_axes {ι : X → M} (hι : IsEmbedding ι) {S : Set M}
    (hr : range ι = S) {A B : Set X} {p : X}
    (c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ c.source) (hc0 : c p = 0)
    (hA : ∀ᶠ z in 𝓝 p, z ∈ A ↔ c z 1 = 0) (hB : ∀ᶠ z in 𝓝 p, z ∈ B ↔ c z 0 = 0) :
    ∃ c', Manifold3.IsCrossingChart S (ι '' A) (ι '' B) (ι p) c' := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ c.target := hc0 ▸ c.map_source hp
  have hcs : c.symm 0 = p := by rw [← hc0, c.left_inv hp]
  have hev : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), q ∈ c.target ∧
      (c.symm q ∈ A ↔ c (c.symm q) 1 = 0) ∧ (c.symm q ∈ B ↔ c (c.symm q) 0 = 0) :=
    Filter.Eventually.and (c.open_target.mem_nhds h0)
      ((c.continuousAt_symm h0).eventually (hcs ▸ hA.and hB))
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let T : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    L.toHomeomorph.trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr0.ne'))
  let d : OpenPartialHomeomorph S ℂ := (hι.toHomeomorph.trans
    (Homeomorph.setCongr hr)).symm.transOpenPartialHomeomorph (c.transHomeomorph T)
  let c' : OpenPartialHomeomorph S ℂ := (d.symm.restrOpen (ball 0 1) isOpen_ball).symm
  have hsymm : ∀ z, ((c'.symm z : S) : M) = ι (c.symm (T.symm z)) := fun z => rfl
  have hT : ∀ z ∈ ball (0 : ℂ) 1, T.symm z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
    fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      have e : T.symm z = L.symm (r • z) := by simp [T]
      rw [e, L.symm.norm_map, norm_smul, Real.norm_of_nonneg hr0.le]
      exact mul_lt_of_lt_one_right hr0 hz
  have hcoord : ∀ z, T.symm z 0 = r * z.re ∧ T.symm z 1 = r * z.im := fun z => by
    constructor <;> simp [T, L]
  refine ⟨c', ?_, ?_, fun z hz => ?_⟩
  · show d.target ∩ ball 0 1 = ball 0 1
    refine inter_eq_right.2 fun z hz => ?_
    simpa [d] using (hball _ (hT z hz)).1
  · have hT0 : T.symm (0 : ℂ) = 0 := by simp [T]
    rw [hsymm, hT0, hcs]
  · obtain ⟨htgt, h1, h2⟩ := hball _ (hT z hz)
    rw [c.right_inv htgt] at h1 h2
    rw [hsymm, hι.injective.mem_set_image, hι.injective.mem_set_image, h1, h2, (hcoord z).1,
      (hcoord z).2]
    simp [hr0.ne']

variable [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A smooth diagram with one basepoint** from a collared surface between the handlebodies of
a splitting and two families of circles on it. -/
theorem isSmoothDiagram_one {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} {H₁ H₂ : Set M}
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hpres : (oX.prod lineOrientation).Preserves o C)
    (h₁ : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t)
    (hr : range (level C) = H₁ ∩ H₂) {a b : Fin g → Circle → X}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (b i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hac : IsConnected (⋃ i, range (a i))ᶜ) (hbc : IsConnected (⋃ i, range (b i))ᶜ)
    (haD : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₁ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = level C (a i u))
    (hbD : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₂ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = level C (b i u))
    (hchart : ∀ i j s t, a i s = b j t → ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X,
      a i s ∈ c.source ∧ c (a i s) = 0 ∧ (∀ᶠ z in 𝓝 (a i s), z ∈ range (a i) ↔ c z 1 = 0) ∧
        ∀ᶠ z in 𝓝 (a i s), z ∈ range (b j) ↔ c z 0 = 0)
    {w : X} (hw : w ∉ (⋃ i, range (a i)) ∪ ⋃ j, range (b j)) :
    IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![w] := by
  have hι : IsEmbedding (level C) := (Continuous.isClosedEmbedding
    (hC.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (hinj e)).isEmbedding
  have hset : ∀ c : Fin g → Circle → X,
      Manifold3.circleSet (fun i => level C ∘ c i) = level C '' ⋃ i, range (c i) := fun c => by
    simp only [Manifold3.circleSet, image_iUnion, range_comp]
  have hsub : ∀ c : Circle → X, range (level C ∘ c) ⊆ H₁ ∩ H₂ := fun c =>
    hr ▸ range_comp_subset_range _ _
  have hconn : ∀ c : Fin g → Circle → X, IsConnected (⋃ i, range (c i))ᶜ →
      IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (level C ∘ c i)) := fun c hc => by
    rw [← hr, show (⋃ i, range (level C ∘ c i)) = level C '' ⋃ i, range (c i) from hset c,
      ← image_compl_eq_range_sdiff_image hι.injective]
    exact hc.image _ hι.continuous.continuousOn
  have htype : Surface.IsOfType X g 0 0 := by
    obtain ⟨e₁⟩ := hH.nonempty_homeomorph_inter
    obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
    exact Surface.isOfType_of_homeomorph_standard
      ((hι.toHomeomorph.trans (Homeomorph.setCongr hr)).trans (e₁.trans e₂))
  refine ⟨htype, hC, hinj, hpres, h₁, h₂, hr, ha, hb, hchart,
    Manifold3.isPointedHeegaardDiagram_one_iff.2
      ⟨⟨hH, fun i => hι.comp (ha i).isEmbedding, fun i => hι.comp (hb i).isEmbedding,
        fun i => hsub _, fun i => hsub _, fun i j hij => ?_, fun i j hij => ?_, fun i => ?_,
        fun i => ?_, hconn a hac, hconn b hbc⟩, fun p hp => ?_, ?_⟩⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective hι.injective (had hij)
  · simp only [range_comp]
    exact disjoint_image_of_injective hι.injective (hbd hij)
  · obtain ⟨F, hF, hFT, hFe⟩ := haD i
    exact Bridge.exists_attachingDisc hH (hι.comp (ha i).isEmbedding) (hsub _) hF hFT hFe
  · obtain ⟨F, hF, hFT, hFe⟩ := hbD i
    exact Bridge.exists_attachingDisc hH.symm (hι.comp (hb i).isEmbedding)
      (inter_comm H₁ H₂ ▸ hsub _) hF hFT hFe
  · change p ∈ Manifold3.circleSet (fun i => level C ∘ a i) ∩
      Manifold3.circleSet (fun i => level C ∘ b i) at hp
    rw [hset, hset, ← image_inter hι.injective] at hp
    obtain ⟨q, ⟨hqa, hqb⟩, rfl⟩ := hp
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hqa
    obtain ⟨j, t, hst⟩ := mem_iUnion.1 hqb
    obtain ⟨c, -, hpc, hc0, hA, hB⟩ := hchart i j s t hst.symm
    have hA' := eventually_mem_range_iff (fun i => (ha i).isEmbedding.continuous) had i s
    have hB' := eventually_mem_range_iff (fun i => (hb i).isEmbedding.continuous) hbd j t
    rw [hst] at hB'
    change ∃ c', Manifold3.IsCrossingChart _ (Manifold3.circleSet fun i => level C ∘ a i)
      (Manifold3.circleSet fun i => level C ∘ b i) _ c'
    rw [hset a, hset b]
    refine exists_isCrossingChart_of_axes hι hr c hpc hc0 ?_ ?_
    · filter_upwards [hA, hA'] with z h h' using h'.symm.trans h
    · filter_upwards [hB, hB'] with z h h' using h'.symm.trans h
  · change level C w ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet (fun i => level C ∘ a i) ∪
      Manifold3.circleSet fun i => level C ∘ b i)
    rw [hset a, hset b, ← image_union, ← hr]
    exact ⟨mem_range_self _, fun h => hw (hι.injective.mem_set_image.1 h)⟩

end FloerAnalysis.Diag

end
