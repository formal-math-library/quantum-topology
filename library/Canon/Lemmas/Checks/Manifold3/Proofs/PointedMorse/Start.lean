/-
Some circles of a pointed Heegaard diagram are read off from a Morse function.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.MorseDiagrams
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Readings
import Canon.Lemmas.FloerAnalysis.CLS.ConnectedSubfamily

/-!
# The first circles of a pointed diagram

On each side of a pointed Heegaard diagram some circles, as many as the genus, cut the surface into
one piece.  A self-indexing Morse function with one minimum and one maximum gives these.

## Main results

* `Checks.MorseDiagrams.isReading_of_values`: the circles of a self-indexing function.
* `Checks.MorseDiagrams.exists_hasReadings`: some circles of a pointed diagram are read off.
-/

noncomputable section

open Set Function Filter Topology Canon
open Manifold (IsSmoothEmbedding)
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

/-- The trajectory through a point is the orbit of the flow. -/
theorem exists_curve_iff {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {φ : ℝ → M → M}
    {X : M → EuclideanSpace ℝ (Fin n)} (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) {p q : M}
    {l : Filter ℝ} : (∃ c : ℝ → M, IsMIntegralCurve (I := 𝓡 n) c (fun x => X x) ∧ c 0 = q ∧
      Tendsto c l (𝓝 p)) ↔ Tendsto (fun t => φ t q) l (𝓝 p) := by
  refine ⟨fun ⟨c, hc, h0, hl⟩ => ?_, fun h => ⟨_, hφ.isIntegralCurve q, hφ.map_zero q, h⟩⟩
  rwa [isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by simp)) hc
    (hφ.isIntegralCurve q) (h0.trans (hφ.map_zero q).symm)] at hl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {ι : Type*} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M} {γ : ι → Circle → M} {g : ℕ} {c : ℝ}

/-- The circles of a self-indexing function with one minimum. -/
theorem isReading_of_values (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hX : IsGradientLike f X)
    (hφ : IsFlowOf φ X) (hval : ∀ p i, HasMorseIndex 3 f p i → f p = c + i) {a₀ : M}
    (h0 : {p | HasMorseIndex 3 f p 0} = {a₀}) (e : Fin g ↪ ι) {a : Fin g → M} (ha : Injective a)
    (har : range a = {p | HasMorseIndex 3 f p 1})
    (hγ : ∀ i, range (γ (e i)) = {x | f x = c + 3 / 2 ∧ Tendsto (fun t => φ t x) atBot (𝓝 (a i))}) :
    IsReading g (c + 3 / 2) f φ γ (Finset.univ.map e) := by
  have hext : ∀ i, extend e a (fun _ => a₀) (e i) = a i := fun i => e.injective.extend_apply _ _ i
  refine ⟨fun p i hi h1 => ?_, ⟨extend e a fun _ => a₀, ?_, ?_, fun i hi => ?_⟩,
    fun p hp x hxp hx hxr => ?_, ?_⟩
  · rw [hval p i hi]
    have : (i : ℝ) ≤ 1 := mod_cast h1
    linarith
  · rw [Finset.coe_map, Finset.coe_univ, image_univ]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hext, hext] at h
    rw [ha h]
  · rw [Finset.coe_map, Finset.coe_univ, image_univ, ← range_comp, ← har]
    exact congrArg range (funext hext)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
    rw [hext, hγ]
  · have hnc : ¬IsCriticalPoint (𝓡 3) f x := fun hc => by
      simp only [hX.flow_eq_self hφ hc] at hx
      exact hxp (tendsto_nhds_unique tendsto_const_nhds hx)
    have hmono := hX.strictMono_height hφ hf hnc
    obtain ⟨q, hq, hxq⟩ := hX.exists_tendsto_atTop hφ (isMorseFunction_of_isGradientLike hf hX) x
    obtain ⟨j, -, hj, -⟩ := exists_charts hX hq
    have h1 : f p ≤ f (φ 0 x) :=
      hmono.monotone.le_of_tendsto ((hf.continuous.tendsto p).comp hx) 0
    have h2 : f (φ 1 x) ≤ f q :=
      hmono.monotone.ge_of_tendsto ((hf.continuous.tendsto q).comp hxq) 1
    have h3 := h1.trans_lt ((hmono zero_lt_one).trans_le h2)
    rw [hval p 1 hp, hval q j hj, add_lt_add_iff_left, Nat.cast_lt] at h3
    have h4 : c + 3 / 2 < f q := by
      have : (2 : ℝ) ≤ j := mod_cast h3
      rw [hval q j hj]
      linarith
    obtain ⟨T, h5, h6⟩ := ((((hf.continuous.tendsto q).comp hxq).eventually_const_lt h4).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc h6 ((hf.continuous.comp (hφ.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn) ⟨by
        simpa only [comp_apply, id, hφ.map_zero] using hxr, h5.le⟩
    exact ⟨φ t x, -t, neg_nonpos.2 ht.1, hty, hφ.neg_apply t x⟩
  · rw [h0, ncard_singleton, Finset.card_map, Finset.card_univ, Fintype.card_fin, add_comm]

/-- Disjoint circles on a connected surface cut it into pieces, each with one of `k` points.  If
there are at least `g + k - 1` circles, some `g` of them cut the surface into one piece. -/
theorem exists_isConnected_sdiff {M : Type*} [TopologicalSpace M] {T : ClosedOrientedManifold 2}
    [ConnectedSpace T.carrier] {j : T.carrier → M} (hj : IsEmbedding j) {n k : ℕ}
    (hn : g + k ≤ n + 1) {c : Fin n → Circle → M} (hc : ∀ i, IsEmbedding (c i))
    (hcs : ∀ i, range (c i) ⊆ range j)
    (hd : Pairwise fun i i' => Disjoint (range (c i)) (range (c i'))) {w : Fin k → M}
    (hw : ∀ i, w i ∈ range j) (hcw : ∀ x ∈ range j \ Manifold3.circleSet c,
      ∃ i, w i ∈ connectedComponentIn (range j \ Manifold3.circleSet c) x) :
    ∃ e : Fin g ↪ Fin n, IsConnected (range j \ Manifold3.circleSet fun i => c (e i)) := by
  classical
  choose a ha using fun (i : Fin n) (u : Circle) => hcs i (mem_range_self u)
  have ha' : ∀ i, j ∘ a i = c i := fun i => funext (ha i)
  have hae : ∀ i, IsEmbedding (a i) := fun i =>
    .of_comp (hj.continuous_iff.2 (ha' i ▸ (hc i).continuous)) hj.continuous (ha' i ▸ hc i)
  choose v hv using hw
  have himg : ∀ s : Set (Fin n), j '' (⋃ i ∈ s, range (a i))ᶜ = range j \ ⋃ i ∈ s, range (c i) :=
    fun s => by
      rw [image_compl_eq_range_sdiff_image hj.injective, image_iUnion₂]
      simp only [← range_comp, ha']
  have : LocallyConnectedSpace T.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hcl : ∀ i, IsClosed (range (a i)) := fun i => (isCompact_range (hae i).continuous).isClosed
  have hint : ∀ i, Dense (range (a i))ᶜ := fun i => interior_eq_empty_iff_dense_compl.1
    (Floer.Heegaard.CurveSystem.interior_range_eq_empty (hae i))
  have hW : ∀ x ∉ ⋃ i, range (a i), ∃ y ∈ Finset.univ.image v,
      y ∈ connectedComponentIn (⋃ i, range (a i))ᶜ x := fun x hx => by
    have h1 : ∀ y, j y ∈ Manifold3.circleSet c ↔ y ∈ ⋃ i, range (a i) := fun y => by
      simp only [Manifold3.circleSet, mem_iUnion, ← ha', range_comp, hj.injective.mem_set_image]
    obtain ⟨i, hi⟩ := hcw (j x) ⟨⟨x, rfl⟩, fun h => hx ((h1 x).1 h)⟩
    refine ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), ?_⟩
    set D := connectedComponentIn (range j \ Manifold3.circleSet c) (j x)
    have hD : D ⊆ range j \ Manifold3.circleSet c := connectedComponentIn_subset _ _
    have h2 : IsPreconnected (j ⁻¹' D) := hj.isInducing.isPreconnected_image.1 (by
      rw [image_preimage_eq_of_subset fun y hy => (hD hy).1]
      exact isPreconnected_connectedComponentIn)
    exact h2.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨⟨x, rfl⟩, fun h => hx ((h1 x).1 h)⟩)
      (fun y hy h => (hD hy).2 ((h1 y).2 h)) (show j (v i) ∈ D by rwa [hv])
  obtain ⟨s, hs, hsc⟩ := FloerAnalysis.exists_subfamily_isPreconnected_compl hcl hint
    (fun i i' hii => (disjoint_image_iff hj.injective).1 (by
      simpa only [← range_comp, ha'] using hd hii)) hW (m := g) (by
      have := Finset.card_image_le (s := Finset.univ) (f := v)
      simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
      omega)
  refine ⟨(s.orderEmbOfFin hs).toEmbedding, ?_⟩
  have h1 : (Manifold3.circleSet fun i => c (s.orderEmbOfFin hs i)) = ⋃ i ∈ s, range (c i) := by
    rw [Manifold3.circleSet, ← Finset.set_biUnion_coe, ← s.range_orderEmbOfFin hs, biUnion_range]
  refine (congrArg (fun A => IsConnected (range j \ A)) h1).mpr ?_
  have h2 := himg s
  simp only [Finset.mem_coe] at h2
  rw [← h2]
  exact ⟨((FloerAnalysis.dense_biUnion_compl hcl hint s).nonempty).image j,
    hsc.image j hj.continuous.continuousOn⟩

open Export.IsDiagramOfFlow in
/-- **Some circles of a pointed diagram are read off from a Morse function**, on each side as many
as the genus. -/
theorem exists_hasReadings {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M} {k : ℕ}
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} (o : Manifold.Orientation (𝓡 3) M)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β i))
    (hP : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    ∃ s t, HasReadings g (3 / 2) H₁ H₂ α β s t := by
  have := h.isHeegaardSplitting.compactSpace
  obtain ⟨T, j, hj, hr, hT⟩ := exists_surface o h
  have := hT.connectedSpace
  have hn : g + k ≤ g + k - 1 + 1 := by have := hP.basepoint_pos; omega
  obtain ⟨e, he⟩ := exists_isConnected_sdiff hj.isEmbedding hn hP.lower_isEmbedding
    (fun i => hr ▸ hP.lower_subset i) hP.lower_disjoint (fun i => hr ▸ (hP.basepoint_mem i).1)
    fun x hx => hr ▸ (hP.lower_component x (hr ▸ hx)).exists
  obtain ⟨e', he'⟩ := exists_isConnected_sdiff hj.isEmbedding hn hP.upper_isEmbedding
    (fun i => hr ▸ hP.upper_subset i) hP.upper_disjoint (fun i => hr ▸ (hP.basepoint_mem i).1)
    fun x hx => hr ▸ (hP.upper_component x (hr ▸ hx)).exists
  obtain ⟨-, -, f, v, a₀, b₀, a, b, hp, rfl, rfl, hα', hβ'⟩ := isDiagramOfFlow_of_isConnected o h
    (fun i => hα (e i)) (fun i => hβ (e' i)) (fun i => hP.lower_subset (e i))
    (fun i => hP.upper_subset (e' i)) (fun i i' hii => hP.lower_disjoint (e.injective.ne hii))
    (fun i i' hii => hP.upper_disjoint (e'.injective.ne hii)) (hr ▸ he) (hr ▸ he')
    (fun i => let ⟨F, hF, hFU, _, hFb⟩ := hP.lower_bounds (e i); ⟨F, hF.continuous, hFU, hFb⟩)
    fun i => let ⟨F, hF, hFU, _, hFb⟩ := hP.upper_bounds (e' i); ⟨F, hF.continuous, hFU, hFb⟩
  have hX : IsGradientLike f v := (Published2.Links.Morse.isGradientLike_iff.1
    (Published3.HeegaardDiagram.isHeegaardFlow_of_pair hp).isGradientLike).2
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.1
  have hz : ∀ p, ∀ i ≤ 3, HasMorseZero f v p i → HasMorseIndex 3 f p i ∧ f p = i := by
    rintro p i hi ⟨χ, h1, h2, h3, h4⟩
    have h5 : f p = i := by simpa [h3] using (h4 p h2).1
    exact ⟨⟨hi, χ, h1, h2, h3, fun x hx => by rw [h5]; exact (h4 x hx).1⟩, h5⟩
  obtain ⟨hf, -, ha, hb, hp0, hp1, hp2, hp3, hpos⟩ := hp
  have hz0 := hz a₀ 0 (by norm_num) hp0
  have hz1 := fun i => hz (a i) 1 (by norm_num) (hp1 i)
  have hz2 := fun i => hz (b i) 2 (by norm_num) (hp2 i)
  have hz3 := hz b₀ 3 le_rfl hp3
  have hall : ∀ p i, HasMorseIndex 3 f p i → i = 0 ∧ p = a₀ ∨ i = 1 ∧ p ∈ range a ∨
      i = 2 ∧ p ∈ range b ∨ i = 3 ∧ p = b₀ := fun p i hi => by
    have hm : p ∈ insert a₀ (range a) ∪ insert b₀ (range b) := by
      by_contra hm
      have h1 := hpos p hm
      rw [(isCriticalPoint_of_hasMorseIndex hf hi).2] at h1
      exact lt_irrefl _ h1
    rcases hm with (rfl | ⟨l, rfl⟩) | (rfl | ⟨l, rfl⟩)
    · exact .inl ⟨hi.unique hz0.1, rfl⟩
    · exact .inr (.inl ⟨hi.unique (hz1 l).1, l, rfl⟩)
    · exact .inr (.inr (.inr ⟨hi.unique hz3.1, rfl⟩))
    · exact .inr (.inr (.inl ⟨hi.unique (hz2 l).1, l, rfl⟩))
  have hval : ∀ p i, HasMorseIndex 3 f p i → f p = i := fun p i hi => by
    rcases hall p i hi with ⟨rfl, rfl⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hz0.2, (hz1 l).2, (hz2 l).2, hz3.2]
  refine ⟨Finset.univ.map e, Finset.univ.map e', f, v, φ, hf, hX, hφ, fun x => ⟨.rfl, .rfl⟩, ?_, ?_⟩
  · have key := isReading_of_values (c := 0) (γ := α) hf hX hφ (fun p i hi => by
      rw [hval p i hi, zero_add]) (a₀ := a₀) (Set.ext fun p => ⟨fun hp => ?_, ?_⟩) e ha
      (Set.ext fun p => ⟨?_, fun hp => ?_⟩) fun i => ?_
    · rwa [zero_add] at key
    · rcases hall p 0 hp with h1 | h1 | h1 | h1 <;> first | exact h1.2 | omega
    · rintro rfl
      exact hz0.1
    · rintro ⟨i, rfl⟩
      exact (hz1 i).1
    · rcases hall p 1 hp with h1 | h1 | h1 | h1 <;> first | exact h1.2 | omega
    · rw [zero_add]
      refine (hα' i).trans (Set.ext fun x => and_congr_right fun _ => ?_)
      exact exists_curve_iff hφ hX.1
  · have hr : (-3 + 3 / 2 : ℝ) = -(3 / 2) := by norm_num
    have key := isReading_of_values (c := -3) (γ := β) hf.neg hX.neg hφ.reverse (fun p i hi => by
      have h1 := (hasMorseIndex_neg_iff hi.1).1 hi
      rw [hval p _ h1, Nat.cast_sub hi.1]
      push_cast
      ring) (a₀ := b₀) (Set.ext fun p => ⟨fun hp => ?_, ?_⟩) e' hb
      (Set.ext fun p => ⟨?_, fun hp => ?_⟩) fun i => ?_
    · rwa [hr] at key
    · rcases hall p 3 ((hasMorseIndex_neg_iff (by norm_num)).1 hp) with h1 | h1 | h1 | h1 <;>
        first | exact h1.2 | omega
    · rintro rfl
      exact (hasMorseIndex_neg_iff (by norm_num)).2 hz3.1
    · rintro ⟨i, rfl⟩
      exact (hasMorseIndex_neg_iff (by norm_num)).2 (hz2 i).1
    · rcases hall p 2 ((hasMorseIndex_neg_iff (by norm_num)).1 hp) with h1 | h1 | h1 | h1 <;>
        first | exact h1.2 | omega
    · rw [hr]
      refine (hβ' i).trans (Set.ext fun x => and_congr neg_inj.symm ?_)
      exact (exists_curve_iff hφ hX.1).trans tendsto_comp_neg_atBot_iff.symm

end Checks.MorseDiagrams
