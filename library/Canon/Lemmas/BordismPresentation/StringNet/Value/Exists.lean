import Canon.Lemmas.BordismPresentation.StringNet.Value.Crossings
import Canon.Lemmas.BordismPresentation.StringNet.Value.Cut

/-!
# Existence of values

A coloured graph in general position with a piece of a disc has a value there.  A piece with at
most one bad point inside, and no stretch or chord besides those at it, is empty, a strand or a
vertex with straight legs; any other piece is cut by a generic separating line into two pieces
with fewer bad points and stretches.

## Main results

* `BordismPresentation.StringNets.exists_hasValue`: a value exists.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ}

/-- A vertex in a piece in general position is a bad interior point. -/
theorem vertex_mem_badPoints (G : ColouredGraph C σ U') (T : Fin G.numEdges → Finset ℝ)
    (hQ : IsPiece Q) (ht : IsTransverse G.toGraphData h Q) {v : Fin G.numVertices} {z : ℂ}
    (hz : z ∈ Q) (hv : G.vertex v = h z) :
    z ∈ interior Q ∩ badPoints G.toGraphData h T :=
  ⟨by_contra fun hn => ht.2.1 z ⟨subset_closure hz, hn⟩ v hv, hQ.subset hz, .inl ⟨v, hv⟩⟩

/-- The time of a bad point is a cut. -/
theorem time_mem_cuts (G : ColouredGraph C σ U') {T : Fin G.numEdges → Finset ℝ}
    (hT : IsCuts G.toGraphData h T) {z₀ : ℂ} (hzb : z₀ ∈ badPoints G.toGraphData h T)
    {e : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (he : G.edge e τ = h z₀) : τ ∈ T e := by
  by_contra hn
  exact notMem_badPoints G hT ⟨hτ.1.lt_of_ne fun e' => hn (e' ▸ (hT e).2.1),
    hτ.2.lt_of_ne fun e' => hn (e' ▸ (hT e).2.2.1)⟩ hn he hzb

/-- A stretch through a bad point ends at it. -/
theorem edge_end_eq (G : ColouredGraph C σ U') {T : Fin G.numEdges → Finset ℝ}
    (hT : IsCuts G.toGraphData h T) {z₀ : ℂ} (hzb : z₀ ∈ badPoints G.toGraphData h T)
    {e : Fin G.numEdges} {a c : ℝ} (hac : IsGap (T e) a c)
    (hz : h z₀ ∈ G.edge e '' Icc a c) : G.edge e a = h z₀ ∨ G.edge e c = h z₀ := by
  obtain ⟨t, ht, hte⟩ := hz
  have htT := time_mem_cuts G hT hzb
    (Icc_subset_Icc ((hT e).1 hac.1).1 ((hT e).1 hac.2.1).2 ht) hte
  rcases ht.1.eq_or_lt with rfl | h1
  · exact .inl hte
  rcases ht.2.eq_or_lt with rfl | h2
  · exact .inr hte
  · exact absurd ⟨h1, h2⟩ (hac.2.2.2 t htT)

variable [T2Space S]

omit [T2Space S] in
/-- Before and after the time of an interior point at a cut there are stretches through the
interior. -/
theorem exists_crossing_sides (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T) {z₀ : ℂ}
    (hzi : z₀ ∈ interior Q) {e : Fin G.numEdges} {τ : ℝ} (hτT : τ ∈ T e)
    (he : G.edge e τ = h z₀) :
    (0 < τ → ∃ a, (e, a, τ) ∈ crossing G.toGraphData h T Q) ∧
      (τ < 1 → ∃ c, (e, τ, c) ∈ crossing G.toGraphData h T Q) := by
  classical
  obtain ⟨hsub, h0, h1, -⟩ := hT e
  have hτ := hsub hτT
  have hev := eventually_mem_image_interior G hd hQ hτ hzi he
  constructor <;> intro hlt
  · have hfar : ∀ᶠ (x : ℝ) in 𝓝[<] τ, ∀ y ∈ T e, y < τ → y < x :=
      (Finset.eventually_all _).2 fun y _ => by
        by_cases hy : y < τ
        · exact ((eventually_gt_nhds hy).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
        · exact .of_forall fun _ h => absurd h hy
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝[<] τ :=
      mem_of_superset (Ioo_mem_nhdsLT hlt) fun x hx => ⟨hx.1.le, hx.2.le.trans hτ.2⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((hev.filter_mono (nhdsWithin_le_iff.2 hI)).and hfar |>.and
        (Ioo_mem_nhdsLT hlt)).exists
    obtain ⟨a, c, hac, hxac⟩ := exists_isGap h0 h1 ⟨hx3.1.le, hx3.2.le.trans hτ.2⟩ fun hxT =>
      (hx2 x hxT hx3.2).false
    have hc : c = τ := le_antisymm (not_lt.1 fun h => hac.2.2.2 τ hτT ⟨hxac.1.trans hx3.2, h⟩)
      (not_lt.1 fun h => (hx2 c hac.2.1 h).not_gt hxac.2)
    subst hc
    exact ⟨a, hac, x, hxac, hx1⟩
  · have hfar : ∀ᶠ (x : ℝ) in 𝓝[>] τ, ∀ y ∈ T e, τ < y → x < y :=
      (Finset.eventually_all _).2 fun y _ => by
        by_cases hy : τ < y
        · exact ((eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
        · exact .of_forall fun _ h => absurd h hy
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝[>] τ :=
      mem_of_superset (Ioo_mem_nhdsGT hlt) fun x hx => ⟨hτ.1.trans hx.1.le, hx.2.le⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := ((hev.filter_mono (nhdsWithin_le_iff.2 hI)).and hfar |>.and
        (Ioo_mem_nhdsGT hlt)).exists
    obtain ⟨a, c, hac, hxac⟩ := exists_isGap h0 h1 ⟨hτ.1.trans hx3.1.le, hx3.2.le⟩ fun hxT =>
      (hx2 x hxT hx3.1).false
    have ha : a = τ := le_antisymm (not_lt.1 fun h => (hx2 a hac.1 h).not_gt hxac.1)
      (not_lt.1 fun h => hac.2.2.2 τ hτT ⟨h, hx3.1.trans hxac.2⟩)
    subst ha
    exact ⟨c, hac, x, hxac, hx1⟩

omit [T2Space S] in
/-- **A stretch at the only bad interior point** runs straight to the frontier. -/
theorem exists_straight_leg (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T) {z₀ : ℂ}
    (hone : interior Q ∩ badPoints G.toGraphData h T = {z₀}) {e : Fin G.numEdges} {a c τ : ℝ}
    (hw : (e, a, c) ∈ crossing G.toGraphData h T Q) (hτ : τ = a ∨ τ = c)
    (he : G.edge e τ = h z₀) :
    ∃ ζ ∈ frontier Q, ∃ x' ∈ Icc a c, x' ≠ τ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        G.edge e ((1 - s) * τ + s * x') = h ((1 - s : ℝ) * z₀ + (s : ℝ) * ζ)) ∧
      ∀ t ∈ Icc a c, G.edge e t ∈ h '' Q → G.edge e t ∈ h '' segment ℝ z₀ ζ := by
  obtain ⟨p, q, x₀, x₁, hq, hax, hlt, hxc, hpq, hiff, -, hend₀, hend₁⟩ :=
    exists_crossing_data G hd hQ hT hw
  have hzi : z₀ ∈ interior Q := (hone.symm.subset rfl : z₀ ∈ _ ∩ _).1
  have hτI : τ ∈ Icc a c := by
    rcases hτ with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hz₀ : p + τ • q = z₀ := hd.injOn (hpq τ hτI).1 (hQ.subset (interior_subset hzi))
    ((hpq τ hτI).2.symm.trans he)
  have hτX : τ ∈ Icc x₀ x₁ := (hiff τ hτI).1 (hz₀.symm ▸ interior_subset hzi)
  have hinj : ∀ x, p + x • q = z₀ → x = τ := fun x hx =>
    smul_left_injective ℝ hq (add_left_cancel (hx.trans hz₀.symm))
  -- the end which is not the bad point is on the frontier
  obtain ⟨x', hx'X, hx'τ, hx'f, hcover⟩ : ∃ x' ∈ Icc x₀ x₁, x' ≠ τ ∧
      p + x' • q ∈ frontier Q ∧ Icc x₀ x₁ ⊆ uIcc τ x' := by
    rcases hτ with rfl | rfl
    · have h0 : x₀ = τ := le_antisymm hτX.1 hax
      refine ⟨x₁, ⟨hlt.le, le_rfl⟩, (h0 ▸ hlt).ne', hend₁.resolve_right fun ⟨_, hi, hb⟩ => ?_,
        by rw [h0, uIcc_of_le hτX.2]⟩
      exact (h0 ▸ hlt).ne' (hinj x₁ (hone.subset ⟨hi, hb⟩))
    · have h1 : x₁ = τ := le_antisymm hxc hτX.2
      refine ⟨x₀, ⟨le_rfl, hlt.le⟩, (h1 ▸ hlt).ne, hend₀.resolve_right fun ⟨_, hi, hb⟩ => ?_,
        by rw [h1, uIcc_of_ge hτX.1]⟩
      exact (h1 ▸ hlt).ne (hinj x₀ (hone.subset ⟨hi, hb⟩))
  have hx'I : x' ∈ Icc a c := Icc_subset_Icc hax hxc hx'X
  refine ⟨_, hx'f, x', hx'I, hx'τ, fun s hs => ?_, fun t ht hmem => ?_⟩
  · have hx : (1 - s) * τ + s * x' ∈ Icc a c :=
      convex_Icc a c hτI hx'I (sub_nonneg.2 hs.2) hs.1 (by ring)
    rw [(hpq _ hx).2, ← hz₀]
    congr 1
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  · obtain ⟨y, hy, hye⟩ := hmem
    obtain rfl := hd.injOn (hQ.subset hy) (hpq t ht).1 (hye.trans (hpq t ht).2)
    refine ⟨_, ?_, hye⟩
    obtain ⟨α, β, hα, hβ, hαβ, heq⟩ : t ∈ segment ℝ τ x' := by
      rw [segment_eq_uIcc]; exact hcover ((hiff t ht).1 hy)
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    rw [← hz₀, ← heq]
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    have : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
    linear_combination p * this

variable [PivotalCategoryB C]

omit [T2Space S] in
/-- Without bad points and stretches the value is that of no graph. -/
theorem hasValue_nil (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    (ht : IsTransverse G.toGraphData h Q) (hB : interior Q ∩ badPoints G.toGraphData h T = ∅)
    (hW : crossing G.toGraphData h T Q = ∅) :
    HasValue G.toGraphData h Q [] (𝟙 (𝟙_ C)) := by
  refine .empty (disjoint_left.2 ?_)
  rintro _ hs ⟨z, hz, rfl⟩
  rcases hs with ⟨v, hv⟩ | hs
  · exact hB.subset (vertex_mem_badPoints G T hQ ht hz hv)
  · obtain ⟨e, t, htI, hte⟩ := mem_iUnion.1 hs
    obtain ⟨a, c, hw, -⟩ := exists_crossing_of_mem G hd hQ hT ht htI hz hte fun hi hb =>
      hB.subset ⟨hi, hb⟩
    exact hW.subset hw

omit [T2Space S] in
/-- One stretch without bad points is a straight strand. -/
theorem exists_hasValue_chord (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    (ht : IsTransverse G.toGraphData h Q) (hB : interior Q ∩ badPoints G.toGraphData h T = ∅)
    {w : Fin G.numEdges × ℝ × ℝ} (hW : crossing G.toGraphData h T Q = {w}) :
    ∃ L c, HasValue G.toGraphData h Q L c := by
  obtain ⟨e, a, c⟩ := w
  have hw : (e, a, c) ∈ crossing G.toGraphData h T Q := hW.symm.subset rfl
  obtain ⟨p, q, x₀, x₁, -, hax, hlt, hxc, hpq, hiff, hint, hend₀, hend₁⟩ :=
    exists_crossing_data G hd hQ hT hw
  have hf₀ := hend₀.resolve_right fun ⟨_, hi, hb⟩ => hB.subset ⟨hi, hb⟩
  have hf₁ := hend₁.resolve_right fun ⟨_, hi, hb⟩ => hB.subset ⟨hi, hb⟩
  have hac : 0 ≤ a ∧ c ≤ 1 := ⟨((hT e).1 hw.1.1).1, ((hT e).1 hw.1.2.1).2⟩
  set μ := (x₀ + x₁) / 2 with hμ
  have hI : ∀ {u w : ℝ}, u ∈ Icc x₀ x₁ → w ∈ Icc x₀ x₁ → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) * u + s * w ∈ Icc x₀ x₁ := fun hu hw s hs =>
    convex_Icc x₀ x₁ hu hw (sub_nonneg.2 hs.2) hs.1 (by ring)
  have hμI : μ ∈ Icc x₀ x₁ := ⟨by linarith, by linarith⟩
  have h₀I : x₀ ∈ Icc x₀ x₁ := ⟨le_rfl, hlt.le⟩
  have h₁I : x₁ ∈ Icc x₀ x₁ := ⟨hlt.le, le_rfl⟩
  have hon : ∀ {u w : ℝ}, u ∈ Icc x₀ x₁ → w ∈ Icc x₀ x₁ → ∀ s ∈ Icc (0 : ℝ) 1,
      G.edge e ((1 - s) * u + s * w) =
        h ((1 - s : ℝ) * (p + u • q) + (s : ℝ) * (p + w • q)) := fun hu hw s hs => by
    rw [(hpq _ (Icc_subset_Icc hax hxc (hI hu hw s hs))).2]
    congr 1
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  have hmono : ∀ {u w : ℝ}, u < w → StrictMonoOn (fun s : ℝ => (1 - s) * u + s * w) (Icc 0 1) :=
    fun huw s _ r _ hsr => by nlinarith
  refine ⟨_, _, .strand e (p + x₀ • q) (p + μ • q) (p + x₁ • q) (fun s => (1 - s) * x₀ + s * μ)
    (fun s => (1 - s) * μ + s * x₁) (hint μ ⟨by linarith, by linarith⟩) hf₀ hf₁ (by simp)
    (hmono (by linarith)) (by fun_prop)
    (fun s hs => Icc_subset_Icc (hac.1.trans hax) (hxc.trans hac.2) (hI h₀I hμI s hs))
    (hmono (by linarith)) (by fun_prop)
    (fun s hs => Icc_subset_Icc (hac.1.trans hax) (hxc.trans hac.2) (hI hμI h₁I s hs))
    (fun s hs => ⟨hon h₀I hμI s hs, hon hμI h₁I s hs⟩) ?_ ?_⟩
  · rintro _ ⟨hs, z, hz, rfl⟩
    rcases hs with ⟨v, hv⟩ | hs
    · exact (hB.subset (vertex_mem_badPoints G T hQ ht hz hv)).elim
    obtain ⟨e', t, htI, hte⟩ := mem_iUnion.1 hs
    obtain ⟨a', c', hw', hta⟩ := exists_crossing_of_mem G hd hQ hT ht htI hz hte fun hi hb =>
      hB.subset ⟨hi, hb⟩
    obtain ⟨rfl, rfl, rfl⟩ : e' = e ∧ a' = a ∧ c' = c := by simpa using hW.subset hw'
    obtain rfl := hd.injOn (hQ.subset hz) (hpq t hta).1 (hte.symm.trans (hpq t hta).2)
    obtain ⟨h2, h3⟩ := (hiff t hta).1 hz
    refine mem_image_of_mem h ?_
    have key : ∀ {u w : ℝ}, t ∈ Icc u w →
        p + t • q ∈ segment ℝ (p + u • q) (p + w • q) := fun {u w} ht => by
      obtain ⟨α, β, hα, hβ, hαβ, heq⟩ : t ∈ segment ℝ u w := Icc_subset_segment ht
      refine ⟨α, β, hα, hβ, hαβ, ?_⟩
      rw [← heq]
      simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      have : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
      linear_combination p * this
    rcases le_total t μ with h4 | h4
    · exact .inl (key ⟨h2, h4⟩)
    · exact .inr (key ⟨h4, h3⟩)
  · rw [disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨z, hz, hzv⟩
    exact hB.subset (vertex_mem_badPoints G T hQ ht hz hzv.symm)

omit [T2Space S] in
/-- A vertex with all stretches at it is a star. -/
theorem exists_hasValue_vertex (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    (ht : IsTransverse G.toGraphData h Q) {z₀ : ℂ}
    (hone : interior Q ∩ badPoints G.toGraphData h T = {z₀})
    (hinc : ∀ w ∈ crossing G.toGraphData h T Q, z₀ ∈ stretchPart G.toGraphData h Q w)
    {v : Fin G.numVertices} (hv : G.vertex v = h z₀) :
    ∃ L c, HasValue G.toGraphData h Q L c := by
  obtain ⟨hzi, hzb⟩ : z₀ ∈ interior Q ∧ z₀ ∈ badPoints G.toGraphData h T := hone.symm.subset rfl
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hleg : ∀ a ∈ G.halfEdges v, ∃ ζ ∈ frontier Q,
      (∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
        MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, G.germ a (ψ s) = h ((1 - s : ℝ) * z₀ + (s : ℝ) * ζ)) ∧
      ∀ a' c', IsGap (T a.1) a' c' → cond a.2 (a' = 0) (c' = 1) → ∀ t ∈ Icc a' c',
        G.edge a.1 t ∈ h '' Q → G.edge a.1 t ∈ h '' segment ℝ z₀ ζ := by
    rintro ⟨e, b⟩ ha
    rw [G.mem_halfEdges] at ha
    cases b
    · have he : G.edge e 1 = h z₀ := by rw [G.edge_one, show G.target e = v from ha, hv]
      obtain ⟨a', hw⟩ := (exists_crossing_sides G hd hQ hT hzi (hT e).2.2.1 he).1 one_pos
      obtain ⟨ζ, hζ, x', hx', hne, hs, hall⟩ :=
        exists_straight_leg G hd hQ hT hone hw (.inr rfl) he
      have hlt : x' < 1 := hx'.2.lt_of_ne hne
      have hx0 : 0 ≤ x' := ((hT e).1 hw.1.1).1.trans hx'.1
      refine ⟨ζ, hζ, ⟨fun s => s * (1 - x'), by simp, fun s _ r _ hsr => by
        show s * (1 - x') < r * (1 - x')
        nlinarith, by fun_prop, fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩,
          fun s hs' => ?_⟩, fun a'' c'' hg hc t => ?_⟩
      · rw [← hs s hs']
        simp only [GraphData.germ, cond_false]
        congr 1
        ring
      · obtain rfl : c'' = 1 := hc
        obtain rfl := hw.1.eq_left hg
        exact hall t
    · have he : G.edge e 0 = h z₀ := by rw [G.edge_zero, show G.source e = v from ha, hv]
      obtain ⟨c', hw⟩ := (exists_crossing_sides G hd hQ hT hzi (hT e).2.1 he).2 one_pos
      obtain ⟨ζ, hζ, x', hx', hne, hs, hall⟩ :=
        exists_straight_leg G hd hQ hT hone hw (.inl rfl) he
      have hlt : 0 < x' := hx'.1.lt_of_ne' hne
      have hx1 : x' ≤ 1 := hx'.2.trans ((hT e).1 hw.1.2.1).2
      refine ⟨ζ, hζ, ⟨fun s => s * x', by simp, fun s _ r _ hsr => by
        show s * x' < r * x'
        nlinarith, by fun_prop, fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩,
          fun s hs' => ?_⟩, fun a'' c'' hg hc t => ?_⟩
      · rw [← hs s hs']
        simp only [GraphData.germ, cond_true]
        congr 1
        ring
      · obtain rfl : a'' = 0 := hc
        obtain rfl := hw.1.eq_right hg
        exact hall t
  choose! ζ hζ hψ hall using hleg
  let L : List (Leg C) := (G.halfEdges v).map fun a => ⟨ζ a, (G.colour a.1, a.2)⟩
  have he : G.ends v = L.map Leg.colour := by simp [L, GraphData.ends, Function.comp_def]
  refine ⟨L, _, .vertex v z₀ he ⟨hzi, ?_, by simp [L], hv, ?_, fun w hw => ?_, ?_⟩⟩
  · simp only [L, List.map_map, List.mem_map, Function.comp_apply]
    rintro _ ⟨a, ha, rfl⟩
    exact hζ a ha
  · intro i a z hi hz
    simp only [L, List.map_map, List.getElem?_map, hi, Option.map_some, Function.comp_apply,
      Option.some.injEq] at hz
    subst hz
    exact hψ a (List.mem_of_getElem? hi)
  · obtain ⟨z, hz, hzw⟩ := hw
    have : z = z₀ := hone.subset (vertex_mem_badPoints G T hQ ht hz hzw.symm)
    exact G.vertex_injective (by rw [hv, ← hzw, this])
  intro e t htI hmem
  obtain ⟨z, hz, hzt⟩ := hmem
  -- the half-edge at an end of the stretch
  have hfinish : ∀ b : Bool, (cond b (G.source e = v) (G.target e = v)) →
      G.edge e t ∈ h '' segment ℝ z₀ (ζ (e, b)) →
      ∃ q ∈ L.map Leg.point, G.edge e t ∈ h '' segment ℝ z₀ q := fun b hb hq =>
    ⟨ζ (e, b), List.mem_map.2 ⟨⟨ζ (e, b), (G.colour e, b)⟩,
      List.mem_map.2 ⟨(e, b), (G.mem_halfEdges v (e, b)).2 hb, rfl⟩, rfl⟩, hq⟩
  have hvert : ∀ u : Fin G.numVertices, h z₀ = G.vertex u → u = v := fun u hu =>
    G.vertex_injective (hu.symm.trans hv.symm)
  by_cases hzz : z = z₀
  · subst hzz
    by_cases h0 : t = 0
    · subst h0
      exact hfinish true (hvert _ (hzt.trans (G.edge_zero e)))
        (hzt ▸ mem_image_of_mem h (left_mem_segment ℝ _ _))
    by_cases h1 : t = 1
    · subst h1
      exact hfinish false (hvert _ (hzt.trans (G.edge_one e)))
        (hzt ▸ mem_image_of_mem h (left_mem_segment ℝ _ _))
    · exact ((G.edge_mem e t ⟨htI.1.lt_of_ne' h0, htI.2.lt_of_ne h1⟩).2
        ⟨v, hv.trans hzt⟩).elim
  obtain ⟨a, c, hw, hta⟩ := exists_crossing_of_mem G hd hQ hT ht htI hz hzt.symm fun hi hb =>
    hzz (hone.subset ⟨hi, hb⟩)
  have hmem : G.edge e t ∈ h '' Q := hzt ▸ mem_image_of_mem h hz
  have hend : ∀ x ∈ T e, G.edge e x = h z₀ → x = 0 ∨ x = 1 := fun x hx hxe => by
    by_contra hn
    rw [not_or] at hn
    exact (G.edge_mem e x ⟨((hT e).1 hx).1.lt_of_ne' hn.1, ((hT e).1 hx).2.lt_of_ne hn.2⟩).2
      ⟨v, hv.trans hxe.symm⟩
  rcases edge_end_eq G hT hzb hw.1 (hinc _ hw).2 with h0 | h0
  · obtain rfl : a = 0 := (hend a hw.1.1 h0).resolve_right fun h1 =>
      absurd ((hT e).1 hw.1.2.1).2 (by linarith [hw.1.2.2.1])
    have hsrc : G.source e = v := hvert _ (h0.symm.trans (G.edge_zero e))
    exact hfinish true hsrc
      (hall (e, true) ((G.mem_halfEdges v (e, true)).2 hsrc) 0 c hw.1 rfl t hta hmem)
  · obtain rfl : c = 1 := (hend c hw.1.2.1 h0).resolve_left fun h1 =>
      absurd ((hT e).1 hw.1.1).1 (by linarith [hw.1.2.2.1])
    have htgt : G.target e = v := hvert _ (h0.symm.trans (G.edge_one e))
    exact hfinish false htgt
      (hall (e, false) ((G.mem_halfEdges v (e, false)).2 htgt) a 1 hw.1 rfl t hta hmem)

omit [T2Space S] in
/-- A cut with its two stretches is a strand with a bend. -/
theorem exists_hasValue_bend (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    (ht : IsTransverse G.toGraphData h Q) {z₀ : ℂ}
    (hone : interior Q ∩ badPoints G.toGraphData h T = {z₀})
    (hinc : ∀ w ∈ crossing G.toGraphData h T Q, z₀ ∈ stretchPart G.toGraphData h Q w)
    (hv : h z₀ ∉ range G.vertex) :
    ∃ L c, HasValue G.toGraphData h Q L c := by
  obtain ⟨hzi, hzb⟩ : z₀ ∈ interior Q ∧ z₀ ∈ badPoints G.toGraphData h T := hone.symm.subset rfl
  obtain ⟨e, τ, hτT, he⟩ := mem_iUnion.1 (hzb.2.resolve_left hv)
  have hτ : τ ∈ Ioo (0 : ℝ) 1 :=
    mem_Ioo_of_edge_eq G ((hT e).1 hτT) he fun u hu => hv ⟨u, hu⟩
  obtain ⟨a, hwl⟩ := (exists_crossing_sides G hd hQ hT hzi hτT he).1 hτ.1
  obtain ⟨c, hwr⟩ := (exists_crossing_sides G hd hQ hT hzi hτT he).2 hτ.2
  obtain ⟨p, hp, x₀, hx₀, hne₀, hon₀, hall₀⟩ :=
    exists_straight_leg G hd hQ hT hone hwl (.inr rfl) he
  obtain ⟨q, hq, x₁, hx₁, hne₁, hon₁, hall₁⟩ :=
    exists_straight_leg G hd hQ hT hone hwr (.inl rfl) he
  have hlt₀ : x₀ < τ := hx₀.2.lt_of_ne hne₀
  have hlt₁ : τ < x₁ := hx₁.1.lt_of_ne' hne₁
  have hI₀ : x₀ ∈ Icc (0 : ℝ) 1 := ⟨((hT e).1 hwl.1.1).1.trans hx₀.1, hlt₀.le.trans hτ.2.le⟩
  have hI₁ : x₁ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le.trans hlt₁.le, hx₁.2.trans ((hT e).1 hwr.1.2.1).2⟩
  have hmaps : ∀ {u w : ℝ}, u ∈ Icc (0 : ℝ) 1 → w ∈ Icc (0 : ℝ) 1 →
      MapsTo (fun s : ℝ => (1 - s) * u + s * w) (Icc 0 1) (Icc 0 1) := fun hu hw s hs =>
    convex_Icc 0 1 hu hw (sub_nonneg.2 hs.2) hs.1 (by ring)
  have hmono : ∀ {u w : ℝ}, u < w → StrictMonoOn (fun s : ℝ => (1 - s) * u + s * w) (Icc 0 1) :=
    fun huw s _ r _ hsr => by nlinarith
  refine ⟨_, _, .strand e p z₀ q (fun s => (1 - s) * x₀ + s * τ)
    (fun s => (1 - s) * τ + s * x₁) hzi hp hq (by simp) (hmono hlt₀) (by fun_prop)
    (hmaps hI₀ (Ioo_subset_Icc_self hτ)) (hmono hlt₁) (by fun_prop)
    (hmaps (Ioo_subset_Icc_self hτ) hI₁) (fun s hs => ⟨?_, hon₁ s hs⟩) ?_ ?_⟩
  · have := hon₀ (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    rw [sub_sub_cancel, add_comm (s * τ), add_comm ((s : ℂ) * z₀)] at this
    exact this
  · rintro _ ⟨hs, z, hz, rfl⟩
    rcases hs with ⟨u, hu⟩ | hs
    · exact (hv ⟨u, (show z = z₀ from hone.subset (vertex_mem_badPoints G T hQ ht hz hu)) ▸
        hu⟩).elim
    by_cases hzz : z = z₀
    · subst hzz
      exact mem_image_of_mem h (.inl (right_mem_segment ℝ p _))
    obtain ⟨e', t, htI, hte⟩ := mem_iUnion.1 hs
    obtain ⟨a', c', hw', hta⟩ := exists_crossing_of_mem G hd hQ hT ht htI hz hte fun hi hb =>
      hzz (hone.subset ⟨hi, hb⟩)
    have hmem : G.edge e' t ∈ h '' Q := hte ▸ mem_image_of_mem h hz
    rw [← hte]
    rcases edge_end_eq G hT hzb hw'.1 (hinc _ hw').2 with h0 | h0
    · obtain ⟨rfl, h3⟩ := eq_of_edge_eq G hτ ((hT e').1 hw'.1.1) (he.trans h0.symm)
      subst h3
      obtain rfl := hwr.1.eq_right hw'.1
      exact image_mono subset_union_right (hall₁ t hta hmem)
    · obtain ⟨rfl, h3⟩ := eq_of_edge_eq G hτ ((hT e').1 hw'.1.2.1) (he.trans h0.symm)
      subst h3
      obtain rfl := hwl.1.eq_left hw'.1
      obtain ⟨y, hy, hye⟩ := hall₀ t hta hmem
      exact ⟨y, .inl (segment_symm ℝ z₀ p ▸ hy), hye⟩
  · rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨z, hz, hzu⟩
    exact hv ⟨u, (show z = z₀ from hone.subset (vertex_mem_badPoints G T hQ ht hz hzu.symm)) ▸
      hzu.symm⟩

omit [T2Space S] [PivotalCategoryB C] in
/-- Stretches through the interior do not arrive at one frontier point from both sides. -/
theorem both_sides_absurd (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    (ht : IsTransverse G.toGraphData h Q) {e : Fin G.numEdges} {a₁ c₁ a₂ c₂ τ : ℝ}
    (hl : (e, a₁, c₁) ∈ crossing G.toGraphData h T Q)
    (hr : (e, a₂, c₂) ∈ crossing G.toGraphData h T Q) (h₁ : c₁ = τ) (h₂ : a₂ = τ) {z : ℂ}
    (hz : z ∈ frontier Q) (he : G.edge e τ = h z) (hτ : τ ∈ Ioo (0 : ℝ) 1) : False := by
  subst h₁ h₂
  obtain ⟨p, q, x₀, x₁, -, hax, hlt, hxc, hpq, hiff, -⟩ := exists_crossing_data G hd hQ hT hl
  obtain ⟨p', q', y₀, y₁, -, hay, hlt', hyc, hpq', hiff', -⟩ := exists_crossing_data G hd hQ hT hr
  have hmem₁ : p + a₂ • q ∈ Q := by
    rw [hd.injOn (hpq a₂ ⟨hl.1.2.2.1.le, le_rfl⟩).1 (hQ.subset (hQ.frontier_subset hz))
      ((hpq a₂ ⟨hl.1.2.2.1.le, le_rfl⟩).2.symm.trans he)]
    exact hQ.frontier_subset hz
  have hmem₂ : p' + a₂ • q' ∈ Q := by
    rw [hd.injOn (hpq' a₂ ⟨le_rfl, hr.1.2.2.1.le⟩).1 (hQ.subset (hQ.frontier_subset hz))
      ((hpq' a₂ ⟨le_rfl, hr.1.2.2.1.le⟩).2.symm.trans he)]
    exact hQ.frontier_subset hz
  have hX₁ := (hiff a₂ ⟨hl.1.2.2.1.le, le_rfl⟩).1 hmem₁
  have hX₂ := (hiff' a₂ ⟨le_rfl, hr.1.2.2.1.le⟩).1 hmem₂
  obtain ⟨d, ς, ε, hε, hς, hg⟩ := ht.2.2 e a₂ hτ z hz he
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ a₂ - x₀ ∧ δ ≤ y₁ - a₂ :=
    ⟨min ε (min (a₂ - x₀) (y₁ - a₂)),
      lt_min hε (lt_min (by linarith) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine (hg δ ⟨hδ, hδ'.1⟩).2.2 ?_
  rcases hς with rfl | rfl
  · have hI : a₂ - 1 * δ ∈ Icc a₁ a₂ := ⟨by linarith [hδ'.2.1], by linarith⟩
    rw [(hpq _ hI).2]
    exact mem_image_of_mem h ((hiff _ hI).2 ⟨by linarith [hδ'.2.1], by linarith [hX₁.2]⟩)
  · have hI : a₂ - -1 * δ ∈ Icc a₂ c₂ := ⟨by linarith, by linarith [hδ'.2.2]⟩
    rw [(hpq' _ hI).2]
    exact mem_image_of_mem h ((hiff' _ hI).2 ⟨by linarith [hX₂.1], by linarith [hδ'.2.2]⟩)

omit [T2Space S] [PivotalCategoryB C] in
/-- Two stretches without bad points at them do not meet in the piece. -/
theorem disjoint_stretchPart (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) {T : Fin G.numEdges → Finset ℝ} (hT : IsCuts G.toGraphData h T)
    (ht : IsTransverse G.toGraphData h Q) (hB : interior Q ∩ badPoints G.toGraphData h T = ∅)
    {w w' : Fin G.numEdges × ℝ × ℝ} (hw : w ∈ crossing G.toGraphData h T Q)
    (hw' : w' ∈ crossing G.toGraphData h T Q) (hne : w ≠ w') :
    Disjoint (stretchPart G.toGraphData h Q w) (stretchPart G.toGraphData h Q w') := by
  obtain ⟨e, a, c⟩ := w
  obtain ⟨e', a', c'⟩ := w'
  rw [disjoint_left]
  rintro z ⟨hz, t, htI, hte⟩ ⟨-, t', htI', hte'⟩
  have h01 : t ∈ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc ((hT e).1 hw.1.1).1 ((hT e).1 hw.1.2.1).2 htI
  have h01' : t' ∈ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc ((hT e').1 hw'.1.1).1 ((hT e').1 hw'.1.2.1).2 htI'
  have hτ : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_edge_eq G h01 hte fun u hu =>
    hB.subset (vertex_mem_badPoints G T hQ ht hz hu)
  obtain ⟨h1, h2⟩ := eq_of_edge_eq G hτ h01' (hte.trans hte'.symm)
  subst h1 h2
  have same : a' = a ∧ c' = c → False := fun ⟨h1, h2⟩ => hne (by rw [h1, h2])
  rcases htI.1.eq_or_lt with rfl | hat
  · rcases htI'.1.eq_or_lt with h3 | hat'
    · exact same ⟨h3, hw.1.eq_right (h3 ▸ hw'.1)⟩
    rcases htI'.2.eq_or_lt with h3 | htc'
    · have hzf : z ∈ frontier Q := ⟨subset_closure hz, fun hi => hB.subset
        ⟨hi, hQ.subset hz, .inr (mem_iUnion.2 ⟨e', _, hw.1.1, hte⟩)⟩⟩
      exact both_sides_absurd G hd hQ hT ht hw' hw h3.symm rfl hzf hte hτ
    · exact hw'.1.2.2.2 _ hw.1.1 ⟨hat', htc'⟩
  rcases htI.2.eq_or_lt with rfl | htc
  · rcases htI'.2.eq_or_lt with h3 | htc'
    · exact same ⟨hw.1.eq_left (h3 ▸ hw'.1), h3.symm⟩
    rcases htI'.1.eq_or_lt with h3 | hat'
    · have hzf : z ∈ frontier Q := ⟨subset_closure hz, fun hi => hB.subset
        ⟨hi, hQ.subset hz, .inr (mem_iUnion.2 ⟨e', _, hw.1.2.1, hte⟩)⟩⟩
      exact both_sides_absurd G hd hQ hT ht hw hw' rfl h3 hzf hte hτ
    · exact hw'.1.2.2.2 _ hw.1.2.1 ⟨hat', htc'⟩
  exact same (hw.1.eq_of_mem hw'.1 ⟨hat, htc⟩ htI')

/-- The numbers of bad interior points and of stretches through the interior, added. -/
noncomputable def complexity (G : GraphData C S) (h : ℂ → S) (T : Fin G.numEdges → Finset ℝ)
    (Q : Set ℂ) : ℕ :=
  (interior Q ∩ badPoints G h T).ncard + (crossing G h T Q).ncard

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [T2Space S]
  [PivotalCategoryB C] in
/-- A part which loses a bad point or a stretch is less complex. -/
theorem complexity_lt {G : GraphData C S} {h : ℂ → S} {T : Fin G.numEdges → Finset ℝ}
    {Q R : Set ℂ} (hinj : InjOn h unitSquare) (hR : R ⊆ Q) {K : Set ℂ} (hK : Disjoint K R)
    (hlose : (∃ z ∈ interior Q ∩ badPoints G h T, z ∈ K) ∨
      ∃ w ∈ crossing G h T Q, stretchPart G h Q w ⊆ K) :
    complexity G h T R < complexity G h T Q := by
  have hfB : (interior Q ∩ badPoints G h T).Finite :=
    (finite_badPoints hinj T).subset inter_subset_right
  have hfW := finite_crossing G h T Q
  have hB : interior R ∩ badPoints G h T ⊆ interior Q ∩ badPoints G h T :=
    inter_subset_inter_left _ (interior_mono hR)
  have hW := crossing_mono G h T hR
  rcases hlose with ⟨z, hz, hzK⟩ | ⟨w, hw, hwK⟩
  · exact Nat.add_lt_add_of_lt_of_le (Set.ncard_lt_ncard ⟨hB, fun hall => disjoint_left.1 hK hzK
      (interior_subset (hall hz).1)⟩ hfB) (Set.ncard_le_ncard hW hfW)
  · refine Nat.add_lt_add_of_le_of_lt (Set.ncard_le_ncard hB hfB) (Set.ncard_lt_ncard ⟨hW,
      fun hall => ?_⟩ hfW)
    obtain ⟨z, hz, hzi⟩ := stretchPart_inter_nonempty (hall hw) hR
    exact disjoint_left.1 hK (hwK hz) (interior_subset hzi)

/-- **Existence of values**: a coloured graph in general position with a piece of a disc has a
value there. -/
theorem exists_hasValue (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (ht : IsTransverse G.toGraphData h Q) : ∃ L c, HasValue G.toGraphData h Q L c := by
  obtain ⟨T, hT⟩ := exists_isCuts G hd
  induction hN : complexity G.toGraphData h T Q using Nat.strong_induction_on generalizing Q with
  | _ N ih =>
  subst hN
  -- cutting along a line which separates two parts of the piece
  have step : ∀ K₁ K₂ : Set ℂ, IsCompact K₁ → Convex ℝ K₁ → IsCompact K₂ → Convex ℝ K₂ →
      Disjoint K₁ K₂ → (K₁ ∩ interior Q).Nonempty → (K₂ ∩ interior Q).Nonempty →
      ((∃ z ∈ interior Q ∩ badPoints G.toGraphData h T, z ∈ K₁) ∨
        ∃ w ∈ crossing G.toGraphData h T Q, stretchPart G.toGraphData h Q w ⊆ K₁) →
      ((∃ z ∈ interior Q ∩ badPoints G.toGraphData h T, z ∈ K₂) ∨
        ∃ w ∈ crossing G.toGraphData h T Q, stretchPart G.toGraphData h Q w ⊆ K₂) →
      ∃ L c, HasValue G.toGraphData h Q L c := by
    intro K₁ K₂ hK₁ hK₁c hK₂ hK₂c hd' h₁ h₂ hl₁ hl₂
    obtain ⟨n, b, hn, hl, hX, hb₁, hb₂⟩ := exists_cutting_line hQ.convex hK₁ hK₁c hK₂ hK₂c hd'
      h₁ h₂ ((finite_badPoints hd.injOn T).union (finite_frontier_support G hd hQ ht))
    have hB : ∀ z ∈ badPoints G.toGraphData h T, (conj n * z).re ≠ b := fun z hz => hX z (.inl hz)
    have hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b :=
      fun z hz hs => hX z (.inr ⟨hz, hs⟩)
    obtain ⟨L₁, c₁, hc₁⟩ := ih _ (complexity_lt hd.injOn inter_subset_left
      (disjoint_left.2 fun z hz hz' => (hb₂ z hz).not_ge hz'.2) hl₂) (hQ.inter_lowerSide n b)
      (ht.inter_lowerSide G hd hT hQ hn hl hB hfr) rfl
    obtain ⟨L₂, c₂, hc₂⟩ := ih _ (complexity_lt hd.injOn inter_subset_left
      (disjoint_left.2 fun z hz hz' => (hb₁ z hz).not_ge hz'.2) hl₁) (hQ.inter_upperSide n b)
      (ht.inter_upperSide G hd hT hQ hn hl hB hfr) rfl
    obtain ⟨V, X, W, a₁, a₂, -, -, -, hv⟩ :=
      exists_cut G hd hQ hn hl hfr (x₁ := ⟨L₁, c₁⟩) (x₂ := ⟨L₂, c₂⟩) hc₁ hc₂
    exact ⟨_, _, hv⟩
  by_cases hB : interior Q ∩ badPoints G.toGraphData h T = ∅
  · rcases (crossing G.toGraphData h T Q).eq_empty_or_nonempty with hW | ⟨w, hw⟩
    · exact ⟨_, _, hasValue_nil G hd hQ hT ht hB hW⟩
    by_cases hsub : crossing G.toGraphData h T Q ⊆ {w}
    · exact exists_hasValue_chord G hd hQ hT ht hB (hsub.antisymm (singleton_subset_iff.2 hw))
    obtain ⟨w', hw', hne⟩ := not_subset.1 hsub
    obtain ⟨hc, hv⟩ := isCompact_convex_stretchPart G hd hQ hT hw
    obtain ⟨hc', hv'⟩ := isCompact_convex_stretchPart G hd hQ hT hw'
    exact step _ _ hc hv hc' hv' (disjoint_stretchPart G hd hQ hT ht hB hw hw' (Ne.symm hne))
      (stretchPart_inter_nonempty hw subset_rfl) (stretchPart_inter_nonempty hw' subset_rfl)
      (.inr ⟨w, hw, subset_rfl⟩) (.inr ⟨w', hw', subset_rfl⟩)
  obtain ⟨z₀, hz₀⟩ := nonempty_iff_ne_empty.2 hB
  by_cases hone : interior Q ∩ badPoints G.toGraphData h T ⊆ {z₀}
  · replace hone := hone.antisymm (singleton_subset_iff.2 hz₀)
    by_cases hinc : ∀ w ∈ crossing G.toGraphData h T Q, z₀ ∈ stretchPart G.toGraphData h Q w
    · by_cases hv : h z₀ ∈ range G.vertex
      · obtain ⟨v, hv⟩ := hv
        exact exists_hasValue_vertex G hd hQ hT ht hone hinc hv
      · exact exists_hasValue_bend G hd hQ hT ht hone hinc hv
    push Not at hinc
    obtain ⟨w, hw, hzw⟩ := hinc
    obtain ⟨hc, hv⟩ := isCompact_convex_stretchPart G hd hQ hT hw
    exact step {z₀} _ isCompact_singleton (convex_singleton z₀) hc hv
      (disjoint_singleton_left.2 hzw) ⟨z₀, rfl, hz₀.1⟩ (stretchPart_inter_nonempty hw subset_rfl)
      (.inl ⟨z₀, hz₀, rfl⟩) (.inr ⟨w, hw, subset_rfl⟩)
  · obtain ⟨z₁, hz₁, hne⟩ := not_subset.1 hone
    exact step {z₀} {z₁} isCompact_singleton (convex_singleton z₀) isCompact_singleton
      (convex_singleton z₁) (disjoint_singleton.2 (Ne.symm hne)) ⟨z₀, rfl, hz₀.1⟩ ⟨z₁, rfl, hz₁.1⟩
      (.inl ⟨z₀, hz₀, rfl⟩) (.inl ⟨z₁, hz₁, rfl⟩)

end BordismPresentation.StringNets
