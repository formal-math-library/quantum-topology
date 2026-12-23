/-
The results of surgery on a graph clasper through one system of solid tori are equivalent links.
-/
import Canon.Lemmas.Clasper.AtlasIsotopy
import Canon.Lemmas.Clasper.SurgeryUnique

/-!
# The result of surgery through one system of solid tori is unique up to isotopy

Two maps which realise surgery on a graph clasper through one system of solid tori differ by a
diffeomorphism which is the identity outside a compact subset of the neighbourhood `N` of the
clasper.  Such a diffeomorphism acts trivially on links up to ambient isotopy, in every Hausdorff
3-manifold, with or without boundary (`Clasper.IsAtlas.equivalent_of_diffeomorph`), so the two
results are equivalent links.

## Main results

* `Clasper.GraphClasper.IsSurgeryTube.exists_diffeomorph_of_isTubeRegluing`: two realisations
  differ by a diffeomorphism, on manifolds with boundary as well.
* `Clasper.Link.equivalent_of_isTubeRegluing`: the two results are equivalent links.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

section Regluing

variable [CompleteSpace E] {ι : Type*} {o : Manifold.Orientation I M}
  {κ ν ν' : ι → ℝ × ℂ → M} {f f' : M → M}

omit [CompleteSpace E] in
/-- A map which carries `f p` to `f' p` off the cores and each new solid torus of one regluing to
that of another exists: the two regluings follow the same rule on the punctured solid tori. -/
theorem IsTubeRegluing.exists_comparisonMap
    (hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (h : IsTubeRegluing o κ o f ν) (h' : IsTubeRegluing o κ o f' ν') :
    ∃ g : M → M, (∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q := by
  have key : ∀ y : M, ∃ z : M, (∀ p, p ∉ GraphClasper.tubeCores κ → f p = y → z = f' p) ∧
      ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x q = y → z = ν' x q := by
    intro y
    by_cases hy : ∃ p, p ∉ GraphClasper.tubeCores κ ∧ f p = y
    · obtain ⟨p₀, hp₀, rfl⟩ := hy
      refine ⟨f' p₀, fun p hp hpe => by rw [h.2.1 hp hp₀ hpe], fun x q hq hqe => ?_⟩
      obtain ⟨s, w⟩ := q
      have hw1 : ‖w‖ < 1 := by simpa using hq.2
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact h.2.2.2.2.2.2.1 x s ⟨p₀, hp₀, hqe.symm⟩
      have hn : ‖(‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖w‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      have hp₁ : κ x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)) ∉
          GraphClasper.tubeCores κ := by
        refine hκ x _ _ ?_ (hn.trans_lt hw1)
        rw [← norm_pos_iff, hn]
        exact norm_pos_iff.2 hw0
      have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, hw1⟩
      have e1 := h.2.2.2.2.2.2.2.2 x w.arg (-s) ‖w‖ hr
      have e2 := h'.2.2.2.2.2.2.2.2 x w.arg (-s) ‖w‖ hr
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e1 e2
      rw [← e2, h.2.1 hp₁ hp₀ (e1.trans hqe)]
    · have hy' : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
          ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
        rw [h.2.2.2.2.2.2.2.1]
        exact mem_univ y
      rcases hy' with ⟨p, hp, rfl⟩ | hy'
      · exact absurd ⟨p, hp, rfl⟩ hy
      · obtain ⟨x₀, q₀, hq₀, rfl⟩ := mem_iUnion.1 hy'
        refine ⟨ν' x₀ q₀, fun p hp hpe => absurd ⟨p, hp, hpe⟩ hy, fun x q hq hqe => ?_⟩
        obtain ⟨rfl, h2, h3⟩ := (h.2.2.2.2.2.1 x x₀ q hq q₀ hq₀).1 hqe
        exact ((h'.2.2.2.2.2.1 x x q hq q₀ hq₀).2 ⟨rfl, h2, h3⟩).symm
  choose g hg1 hg2 using key
  exact ⟨g, fun p hp => hg1 (f p) p hp rfl, fun x q hq => hg2 (ν x q) x q hq rfl⟩

/-- The comparison map of two regluings which agree with the identity near the boundary is
smooth. -/
theorem IsTubeRegluing.contMDiff_comparisonMap [IsManifold I ∞ M]
    (hC : IsClosed (GraphClasper.tubeCores κ)) (h : IsTubeRegluing o κ o f ν)
    (h' : IsTubeRegluing o κ o f' ν')
    (hb : ∀ p ∈ I.boundary M, ∀ᶠ q in 𝓝 p, f q = q ∧ f' q = q) {g : M → M}
    (hg1 : ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p)
    (hg2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q) :
    ContMDiff I I ∞ g := by
  intro y
  have hy : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
      ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
    rw [h.2.2.2.2.2.2.2.1]
    exact mem_univ y
  rcases hy with ⟨p, hp, rfl⟩ | hy
  · have hopen : (GraphClasper.tubeCores κ)ᶜ ∈ 𝓝 p := hC.isOpen_compl.mem_nhds hp
    by_cases hpb : p ∈ I.boundary M
    · have hp0 := hb p hpb
      rw [hp0.self_of_nhds.1]
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hp0, hopen] with q hq hq'
      calc g q = g (f q) := by rw [hq.1]
        _ = f' q := hg1 q hq'
        _ = q := hq.2
    · have hint : I.IsInteriorPoint p :=
        (I.isInteriorPoint_or_isBoundaryPoint p).resolve_right hpb
      have hl : IsLocalDiffeomorphAt I I ∞ f p :=
        Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
          (by filter_upwards [hopen] with q hq using h.1.contMDiffAt (hC.isOpen_compl.mem_nhds hq))
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.1 p hp))
      have hev : ∀ᶠ y in 𝓝 (f p), hl.localInverse y ∈ (GraphClasper.tubeCores κ)ᶜ ∧
          f (hl.localInverse y) = y :=
        Eventually.and (hl.localInverse_contMDiffAt.continuousAt.eventually_mem
          (by rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hopen))
          hl.localInverse_eventuallyEq_right
      have h1 : ContMDiffAt I I ∞ (f' ∘ hl.localInverse) (f p) :=
        ContMDiffAt.comp (f p)
          (by rw [hl.localInverse_left_inv hl.localInverse_mem_target]
              exact h'.1.contMDiffAt hopen) hl.localInverse_contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      conv_lhs => rw [← hy.2]
      exact hg1 _ hy.1
  · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
    have ho : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
      isOpen_univ.prod Metric.isOpen_ball
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ (ν x) q :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (by
          filter_upwards [ho.mem_nhds hq] with r hr using
            (h.2.2.2.1 x).contMDiffAt (ho.mem_nhds hr))
        (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.2.1 x q hq))
    have hev : ∀ᶠ y in 𝓝 (ν x q), hl.localInverse y ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 ∧
        ν x (hl.localInverse y) = y :=
      Eventually.and (hl.localInverse_contMDiffAt.continuousAt.eventually_mem
        (by rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact ho.mem_nhds hq))
        hl.localInverse_eventuallyEq_right
    have h1 : ContMDiffAt I I ∞ (ν' x ∘ hl.localInverse) (ν x q) :=
      ContMDiffAt.comp (ν x q)
        (by rw [hl.localInverse_left_inv hl.localInverse_mem_target]
            exact (h'.2.2.2.1 x).contMDiffAt (ho.mem_nhds hq)) hl.localInverse_contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    conv_lhs => rw [← hy.2]
    exact hg2 x _ hy.1

omit [CompleteSpace E] in
/-- Every map that carries `f p` to `f' p` and each new solid torus to the other one is inverted
by every map that carries them back. -/
theorem IsTubeRegluing.comparisonMap_leftInverse (h : IsTubeRegluing o κ o f ν) {g g' : M → M}
    (hg1 : ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p)
    (hg2 : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g (ν x q) = ν' x q)
    (hg1' : ∀ p, p ∉ GraphClasper.tubeCores κ → g' (f' p) = f p)
    (hg2' : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, g' (ν' x q) = ν x q) (y : M) :
    g' (g y) = y := by
  have hy : y ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
      ⋃ x, ν x '' ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) := by
    rw [h.2.2.2.2.2.2.2.1]
    exact mem_univ y
  rcases hy with ⟨p, hp, rfl⟩ | hy
  · rw [hg1 p hp, hg1' p hp]
  · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hy
    rw [hg2 x q hq, hg2' x q hq]

/-- **Two regluings inside the manifold along the same solid tori differ by a diffeomorphism**,
also when the manifold has a boundary, near which both are the identity. -/
theorem IsTubeRegluing.exists_diffeomorph [IsManifold I ∞ M]
    (hC : IsClosed (GraphClasper.tubeCores κ))
    (hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (h : IsTubeRegluing o κ o f ν) (h' : IsTubeRegluing o κ o f' ν')
    (hb : ∀ p ∈ I.boundary M, ∀ᶠ q in 𝓝 p, f q = q ∧ f' q = q) :
    ∃ g : M ≃ₘ⟮I, I⟯ M, ∀ p, p ∉ GraphClasper.tubeCores κ → g (f p) = f' p := by
  obtain ⟨g, hg1, hg2⟩ := h.exists_comparisonMap hκ h'
  obtain ⟨g', hg1', hg2'⟩ := h'.exists_comparisonMap hκ h
  exact ⟨{ toFun := g
           invFun := g'
           left_inv := h.comparisonMap_leftInverse hg1 hg2 hg1' hg2'
           right_inv := h'.comparisonMap_leftInverse hg1' hg2' hg1 hg2
           contMDiff_toFun := h.contMDiff_comparisonMap hC h' hb hg1 hg2
           contMDiff_invFun := h'.contMDiff_comparisonMap hC h
             (fun p hp => (hb p hp).mono fun q hq => hq.symm) hg1' hg2' }, hg1⟩

end Regluing

variable {o : Manifold.Orientation I M}

/-- **Two realisations of surgery through one system of solid tori differ by a diffeomorphism
supported in the neighbourhood of the clasper**, also when the manifold has a boundary. -/
theorem GraphClasper.IsSurgeryTube.exists_diffeomorph_of_isTubeRegluing [CompleteSpace E]
    [T2Space M] [IsManifold I ∞ M] {S₀ : Set M} {G : GraphClasper o S₀} {N : Set M}
    {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M} (hκ : G.IsSurgeryTube N κ)
    (h : IsTubeRegluing o κ o f ν) (h' : IsTubeRegluing o κ o f' ν') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p) :
    ∃ (g : M ≃ₘ⟮I, I⟯ M) (C : Set M), IsCompact C ∧ C ⊆ N ∧
      (∀ p, p ∉ C → g p = p) ∧ ∀ p ∈ S₀, g (f p) = f' p := by
  have hNint : N ⊆ I.interior M := by
    obtain ⟨ends, twist, χ, hA, rfl, -⟩ := hκ
    intro x hx
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact (hA.2.1 c p hp).1
  have hCc := hκ.isFramedTubes
  have hcores : IsCompact (tubeCores κ) := hκ.isCompact_tubeCores
  obtain ⟨g, hg⟩ := h.exists_diffeomorph hcores.isClosed
    (fun x t w hw0 hw1 => hκ.apply_notMem_tubeCores x t hw0 hw1.le) h' (fun p hp => by
      have hn : p ∉ K ∪ K' := fun hm => by
        have h1 : p ∈ I.interior M := hNint (union_subset hKN hKN' hm)
        rw [← ModelWithCorners.compl_boundary] at h1
        exact h1 hp
      filter_upwards [(hK.union hK').isClosed.isOpen_compl.mem_nhds hn] with q hq
      exact ⟨hfK q fun hm => hq (Or.inl hm), hfK' q fun hm => hq (Or.inr hm)⟩)
  refine ⟨g, K ∪ K' ∪ tubeCores κ, (hK.union hK').union hcores,
    union_subset (union_subset hKN hKN') hκ.tubeCores_subset, fun p hp => ?_,
    fun p hp => hg p (hκ.subset_compl_tubeCores hp)⟩
  have h1 := hg p fun hm => hp (Or.inr hm)
  rwa [hfK p fun hm => hp (Or.inl (Or.inl hm)), hfK' p fun hm => hp (Or.inl (Or.inr hm))] at h1

namespace Link

variable [T2Space M] {a c : ℕ} {P : Fin a × Bool → M}

/-- **Through one system of solid tori the result of surgery is unique up to equivalence**, in
every Hausdorff manifold, with or without boundary. -/
theorem equivalent_of_isTubeRegluing {γ γ₁ γ₂ : Link I M P c}
    {G : GraphClasper o γ.carrier} {N : Set M}
    {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M} (hκ : G.IsSurgeryTube N κ)
    (h : IsTubeRegluing o κ o f ν) (h' : IsTubeRegluing o κ o f' ν') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p)
    (h₁a : ∀ i t, γ₁.arc i t = f (γ.arc i t)) (h₁ : ∀ j s, γ₁.toFun j s = f (γ.toFun j s))
    (h₂a : ∀ i t, γ₂.arc i t = f' (γ.arc i t)) (h₂ : ∀ j s, γ₂.toFun j s = f' (γ.toFun j s)) :
    γ₁.Equivalent γ₂ := by
  have := γ.isManifold
  obtain ⟨ends, twist, χ, hA, hN, hκ'⟩ := id hκ
  rcases isEmpty_or_nonempty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) with hc | hc
  · rw [iUnion_of_empty] at hN
    have hid : ∀ {u : M → M} {L : Set M}, L ⊆ N → (∀ p, p ∉ L → u p = p) → ∀ p, u p = p :=
      fun hLN hu p => hu p fun hp => by simpa [hN] using hLN hp
    have e : γ₁ = γ₂ := Link.ext (fun i t => by rw [h₁a, h₂a, hid hKN hfK, hid hKN' hfK'])
      fun j s => by rw [h₁, h₂, hid hKN hfK, hid hKN' hfK']
    exact e ▸ Equivalent.refl γ₁
  obtain ⟨c₀⟩ := hc
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [hA.finrank_eq c₀]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨g, C, hC, hCN, hgC, hg⟩ :=
    hκ.exists_diffeomorph_of_isTubeRegluing h h' hK hKN hfK hK' hKN' hfK'
  refine hA.equivalent_of_diffeomorph g hC (hN ▸ hCN) hgC (fun i t => ?_) fun j s => ?_
  · rw [h₂a, h₁a, hg _ (γ.arc_mem_carrier i t)]
  · rw [h₂, h₁, hg _ (γ.circle_mem_carrier j s)]

end Link

end Clasper
