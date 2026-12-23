/-
The part below the middle level of a height with one maximum.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Recognition
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopColumns
import Canon.Lemmas.BorderedFloer.DiagramExistence.SaddleTubes

/-!
# Below the middle level

The saddles below the middle level have slabs as thin as one likes.  The middles of their rims
are the ascending circles, and what lies below the middle level outside the open slabs consists
of the columns up to a continuous height, which is the middle one outside any given neighbourhood
of the feet.

## Main definitions

* `BorderedFloer.IsLowerSlabs`: slabs, ascending circles and tops of the columns below the middle
  level.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_isLowerSlabs`: **they exist**.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BorderedFloer

open Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N}
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}

/-- Slabs of the saddles below the middle level `c`, narrow enough to miss the columns outside
`U`, with their ascending circles `a` and the height `T` up to which the columns stay outside
them. -/
structure IsLowerSlabs (W : BordismB M N) (f : W.carrier → ℝ) (δ low high c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (U : Set M.carrier) {n : ℕ}
    (e : Fin n → Sutured.SlabPoint → W.carrier) (a : Fin n → Circle → W.carrier)
    (T : M.carrier → ℝ) : Prop where
  /-- The slabs are embedded. -/
  isEmbedding : ∀ i, Topology.IsEmbedding (e i)
  /-- The slabs are disjoint. -/
  disjoint : Pairwise (Disjoint on fun i => range (e i))
  /-- They lie off the boundary and below the middle level. -/
  height : ∀ i w, f (e i w) ∈ Ioc 0 c
  /-- They meet the middle level in their rims. -/
  height_eq_iff : ∀ i w, f (e i w) = c ↔ ‖(w.1 : E2)‖ = 1
  /-- Outside `U` they miss the columns. -/
  notMem_range_column : ∀ i x, x ∉ U → ∀ h ∈ Icc 0 c, column W f δ c Θ h x ∉ range (e i)
  /-- The circles are smooth. -/
  contMDiff_circle : ∀ i, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ (a i)
  /-- The circles have no double points. -/
  injective_circle : ∀ i, Injective (a i)
  /-- The circles are immersed. -/
  injective_mfderiv_circle : ∀ i z, Injective (mfderiv (𝓡 1) (𝓡∂ 3) (a i) z)
  /-- The circles are the middles of the rims. -/
  range_circle : ∀ i, range (a i) = middleRim e i
  /-- Together they are the points of the middle level that come from saddles below. -/
  iUnion_range_circle : (⋃ i, range (a i)) =
    {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧
      Tendsto (fun t => Θ t q) atBot (𝓝 p)}
  /-- The top is continuous. -/
  continuous_top : Continuous T
  /-- The top is between the boundary and the middle level. -/
  top_mem : ∀ x, T x ∈ Ioc 0 c
  /-- Outside `U` the top is the middle level. -/
  top_eq : ∀ x, x ∉ U → T x = c
  /-- The columns are defined up to the top. -/
  top_mem_domain : ∀ x, ∀ h ∈ Icc 0 (T x), (h, x) ∈ columnDomain W f δ low high Θ
  /-- Outside the open slabs there are just the columns up to their tops. -/
  complement_eq : slabComplement e {q | f q ≤ c} =
    {q | ∃ x, ∃ h ∈ Icc 0 (T x), column W f δ c Θ h x = q}

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)

include F

omit [IsEmpty N.carrier] in
/-- Between half the width and the middle level the zeros are the saddles below. -/
theorem eq_low_of_mem_Icc {q : W.carrier} (hq : f q - c ∈ Icc (δ / 2 - c) 0) (hv : v' q = 0) :
    Canon.IsCriticalPoint (𝓡∂ 3) f q ∧ f q = low :=
  F.eq_low_of_zero ⟨by linarith [hq.1, F.height.pos], by linarith [hq.2, F.mem.2]⟩ hv

omit [IsEmpty N.carrier] F in
/-- The part of the collar over an open set is open. -/
theorem isOpen_inCollar_image {U : Set M.carrier} (hU : IsOpen U) :
    IsOpen (W.inCollar '' ({r | r.1.1 0 ∈ Ioo 0 δ} ∩ Prod.snd ⁻¹' U)) :=
  W.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenMap _
    ((isOpen_Ioo.preimage (by fun_prop)).inter (hU.preimage continuous_snd))

/-- **The slabs below the middle level exist**, missing the columns outside any neighbourhood of
the feet. -/
theorem exists_isLowerSlabs {U : Set M.carrier} (hU : IsOpen U)
    (hfeet : columnFeet W f δ low Θ ⊆ U) :
    ∃ (n : ℕ) (e : Fin n → Sutured.SlabPoint → W.carrier) (a : Fin n → Circle → W.carrier)
      (T : M.carrier → ℝ), IsLowerSlabs W f δ low high c Θ U e a T := by
  have hd := F.height.pos
  have hll := F.height.lt_low
  obtain ⟨hlc, hch⟩ := F.mem
  set g : W.carrier → ℝ := fun q => f q - c
  set β := δ / 2 - c
  obtain ⟨n, p, Φ, hp, hΦ, hrange⟩ := F.exists_saddles
  have hlow : ∀ j, Canon.IsCriticalPoint (𝓡∂ 3) f (p j) ∧ f (p j) = low := fun j =>
    hrange.subset (mem_range_self j)
  set O := W.inCollar '' ({r | r.1.1 0 ∈ Ioo 0 δ} ∩ Prod.snd ⁻¹' U)
  have hbase : ∀ x, collarBase W δ x ∈ O ↔ x ∈ U := fun x => by
    refine ⟨?_, fun hx => ⟨(Manifold.halfLineMk (δ / 2), x), ⟨?_, hx⟩, rfl⟩⟩
    · rintro ⟨r, hr, e⟩
      have h2 : r.2 = x := congrArg Prod.snd (W.injective_inCollar e)
      exact h2 ▸ hr.2
    · show (Manifold.halfLineMk (δ / 2)).1 0 ∈ Ioo 0 δ
      rw [show (Manifold.halfLineMk (δ / 2)).1 0 = δ / 2 from
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)]
      constructor <;> linarith
  obtain ⟨r, η, htube, hland⟩ := Sutured.exists_isSaddleTube (β := β) (c := low - c)
    F.flow hΦ hp (fun q hq hv => hrange ▸ F.eq_low_of_mem_Icc hq hv)
    (fun j => congrArg (· - c) (hlow j).2) (by simp only [β]; linarith) (by linarith)
    (isOpen_inCollar_image hU) fun y hy j hlim => by
      obtain ⟨x, rfl⟩ := F.exists_collarBase_eq (q := y) (by simp only [β] at hy; linarith)
      exact (hbase x).2 (hfeet ⟨p j, (hlow j).1, (hlow j).2, hlim⟩)
  set e := Sutured.saddleSlab g Θ (fun _ => 0) Φ r η
  have hcircle : ∀ i, ∃ L : Circle → W.carrier, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ L ∧ Injective L ∧
      (∀ z, Injective (mfderiv (𝓡 1) (𝓡∂ 3) L z)) ∧
      range L = {q | q ∈ (𝓡∂ 3).interior W.carrier ∧ g q = 0 ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 (p i))} := fun i => by
    refine (hΦ i).exists_ascendingCircle F.flow (by simp only [g, (hlow i).2]; linarith)
      fun q h1 h2 hv => ?_
    simp only [g, (hlow i).2] at h1 h2
    have h3 := (F.eq_low_of_mem_Icc (q := q) ⟨by linarith, h2⟩ hv).2
    linarith
  choose a ha1 ha2 ha3 ha4 using hcircle
  set T : M.carrier → ℝ := fun x => c + Sutured.faceHeight g Θ β e (collarBase W δ x)
  have hgb : ∀ x, g (collarBase W δ x) = β := fun x => by simp only [g, β, F.f_collarBase]
  have hfe : ∀ i w, f (e i w) ∈ Ioc (δ / 2) c := fun i w => by
    obtain ⟨h1, h2⟩ := (htube.saddleSlab_height i w).1
    simp only [β] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hT : ∀ x, T x ∈ Ioc (δ / 2) c := fun x => by
    obtain ⟨h1, h2⟩ := htube.faceHeight_mem (collarBase W δ x)
    simp only [β] at h1
    exact ⟨by simp only [T]; linarith, by simp only [T]; linarith⟩
  have hnot : ∀ x, x ∉ U → collarBase W δ x ∉ Sutured.faceLanding g Θ β e := fun x hx hmem =>
    hx ((hbase x).1 (hland hmem))
  have hdom : ∀ x, ∀ h ∈ Icc 0 (T x), (h, x) ∈ columnDomain W f δ low high Θ := fun x h hh => by
    by_cases hx : x ∈ columnFeet W f δ low Θ
    swap
    · exact .inr ⟨⟨hh.1, (hh.2.trans (hT x).2).trans_lt hch⟩, hx⟩
    obtain ⟨q, -, hl, hlim⟩ := hx
    obtain ⟨t, ht⟩ := htube.exists_time_segment (hgb x)
      (b := Sutured.faceHeight g Θ β e (collarBase W δ x)) ⟨(htube.faceHeight_mem _).1.le, le_rfl⟩
    have h1 : g (Θ t (collarBase W δ x)) < g q :=
      ((F.flow.strictMono_height (F.field_collarBase x)) (lt_add_one t)).trans_le
        ((F.flow.monotone_height (collarBase W δ x)).ge_of_tendsto
          ((F.flow.contMDiff_height.continuous.tendsto q).comp hlim) (t + 1))
    simp only [g, hl] at h1 ht
    rw [ht] at h1
    exact .inl ⟨hh.1, hh.2.trans_lt (by simp only [T]; linarith)⟩
  have hrim : ∀ i, range (a i) = middleRim e i := fun i => by
    rw [ha4 i]
    ext q
    constructor
    · rintro ⟨-, hq, hlim⟩
      obtain ⟨w, hw, he⟩ := htube.exists_slab_eq_of_tendsto i hq.le hlim
      exact ⟨w, ⟨(htube.saddleSlab_height i w).2.1 (he ▸ hq), hw⟩, he⟩
    · rintro ⟨w, ⟨hn, hw⟩, rfl⟩
      exact ⟨(F.height.isInteriorPoint_iff _).2 ((half_pos hd).trans (hfe i w).1),
        (htube.saddleSlab_height i w).2.2 hn, htube.tendsto_atBot_slab i hw⟩
  refine ⟨n, e, a, T, ⟨htube.isEmbedding_saddleSlab, htube.disjoint_saddleSlab,
    fun i w => ⟨(half_pos hd).trans (hfe i w).1, (hfe i w).2⟩,
    fun i w => ⟨fun hw => (htube.saddleSlab_height i w).2.1 (sub_eq_zero.2 hw),
      fun hw => sub_eq_zero.1 ((htube.saddleSlab_height i w).2.2 hw)⟩,
    ?_, ha1, ha2, ha3, hrim, ?_, ?_, fun x => ⟨(half_pos hd).trans (hT x).1, (hT x).2⟩,
    fun x hx => ?_, hdom, ?_⟩⟩
  · intro i x hx h hh
    have hd' : (h, x) ∈ columnDomain W f δ low high Θ :=
      .inr ⟨⟨hh.1, hh.2.trans_lt hch⟩, fun hf => hx (hfeet hf)⟩
    rintro ⟨w, hw⟩
    have hh' : δ / 2 < h := by
      have h1 := (hfe i w).1
      rwa [hw, F.f_column hd'] at h1
    refine (htube.notMem_range_of_notMem (hgb x) (hnot x hx) (b := h - c)
      ⟨by simp only [β]; linarith, by linarith [hh.2]⟩).2 i ⟨w, ?_⟩
    rw [← F.column_eq hd' (by show 0 < h; linarith)]
    exact hw
  · ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [ha4 i] at hi
      exact ⟨sub_eq_zero.1 hi.2.1, p i, (hlow i).1, (hlow i).2, hi.2.2⟩
    · rintro ⟨hq, s, hs, hsl, hlim⟩
      obtain ⟨i, rfl⟩ : s ∈ range p := hrange ▸ ⟨hs, hsl⟩
      exact ⟨i, ha4 i ▸ ⟨(F.height.isInteriorPoint_iff q).2 (by linarith),
        sub_eq_zero.2 hq, hlim⟩⟩
  · exact continuous_const.add (htube.continuousOn_faceHeight.comp_continuous
      (contMDiff_collarBase (W := W) (δ := δ)).continuous hgb)
  · simp only [T, Sutured.faceHeight_of_notMem (hnot x hx), add_zero]
  · ext q
    constructor
    · rintro ⟨hq, hout⟩
      rcases lt_or_ge (f q) (δ / 2) with hlt | hge
      · obtain ⟨s, hs, rfl⟩ := F.height.exists_inCollar (x := q) (by linarith)
        refine ⟨s.2, f (W.inCollar s),
          ⟨F.height.nonneg _, hlt.le.trans (hT s.2).1.le⟩, ?_⟩
        rw [column, if_pos (by linarith)]
        exact congrArg (fun u => W.inCollar (u, s.2)) (hs ▸ Manifold.halfLineMk_coord s.1)
      have hI : g q ∈ Icc β 0 := ⟨by simp only [g, β]; linarith, sub_nonpos.2 hq⟩
      obtain ⟨hex, hle⟩ := (htube.mem_slabFree_iff hI).1
        ⟨hI, fun i hi => hout (mem_iUnion.2 ⟨i, hi⟩)⟩
      have hy : g (Sutured.levelPoint g Θ β q) = β :=
        Sutured.IsHeightFlow.height_levelPoint hex
      obtain ⟨x, hx⟩ := F.exists_collarBase_eq (q := Sutured.levelPoint g Θ β q)
        (by simp only [g, β] at hy ⊢; linarith)
      rw [← hx] at hle
      have hfq : f q ∈ Icc 0 (T x) := ⟨by linarith, by
        simp only [T]
        linarith [show f q - c ≤ _ from hle]⟩
      refine ⟨x, f q, hfq, ?_⟩
      have hv : v' q ≠ 0 := fun hv => by
        obtain ⟨t, ht⟩ := hex
        rw [F.flow.flow_of_eq_zero hv] at ht
        exact htube.field_ne_zero_of_eq_lower ht hv
      rw [F.column_eq (hdom x _ hfq) (by show 0 < f q; linarith), hx]
      exact (F.flow.levelPoint_levelPoint hv (c := f q - c) ⟨0, by rw [F.flow.map_zero]⟩ β).trans
        (F.flow.levelPoint_self hv rfl)
    · rintro ⟨x, h, hh, rfl⟩
      have hfh : f (column W f δ c Θ h x) = h := F.f_column (hdom x h hh)
      refine ⟨by show f _ ≤ c; linarith [hh.2, (hT x).2], fun hmem => ?_⟩
      obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hmem
      have hh' : δ / 2 < h := hfh ▸ he ▸ (hfe i w).1
      have hI : g (column W f δ c Θ h x) ∈ Icc β 0 := by
        simp only [g, hfh, β]
        constructor <;> linarith [hh.2, (hT x).2]
      have hl : Sutured.levelPoint g Θ β (column W f δ c Θ h x) = collarBase W δ x :=
        F.levelPoint_column (hdom x h hh) (by show 0 < h; linarith)
      refine ((htube.mem_slabFree_iff hI).2 ⟨?_, ?_⟩).2 i ⟨w, hw, he⟩
      · obtain ⟨t, ht⟩ : ∃ t, Θ t (column W f δ c Θ h x) = collarBase W δ x := ⟨_, hl⟩
        exact ⟨t, (congrArg g ht).trans (hgb x)⟩
      · rw [hl]
        simp only [hfh]
        have := hh.2
        simp only [T] at this
        linarith

end IsMiddleFlow

end BorderedFloer
