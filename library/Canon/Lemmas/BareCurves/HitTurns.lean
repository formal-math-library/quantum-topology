/-
Lemmas only: the turns of a moving four-chain about the boundary of a surface.
-/
import Canon.Lemmas.BareCurves.BoundaryZeros
import Canon.Lemmas.BareCurves.HitBalance
import Canon.Lemmas.BareCurves.HitNumber
import Canon.Lemmas.BareCurves.HitRim

/-!
# Hits and turns

A surface and a four-chain leave a threefold in different directions. When the direction of the
chain moves and turns about the boundary of the surface, hits run into the boundary.

## Main results

* `BareCurves.HasHits.sub_eq_neg_sum`: **with each turn the surface loses a hit**.

This file contains definitions for lemmas only.
-/

open EmbeddedContact.Ends Filter Function Knot Manifold Set SignedZeros SkeinCount Topology
  TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {U : Opens R3} {j : U → Room} {N : U → R3 →L[ℝ] Room}
  {K : Set S} {f : S → Room}

/-- The two edges of the chain: the first for `true` and the second for `false`. -/
def edgePart (edge : U ⊕ U → W) (b : Bool) (m : U) : W := edge (if b then .inl m else .inr m)

/-- Both edges of the moving chain, with disjoint blocks. -/
theorem exists_isFan_isBlock (hj : IsCore j N) {P : Set U} (hP : IsOpen P) {g : ℝ → W → Room}
    {V : ℝ → U → R3} {edge : U ⊕ U → W}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ fun q : ℝ × W => g q.1 q.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3) ∞ fun q : ℝ × U => V q.1 q.2)
    (hwall : ∀ s ∈ Icc (0 : ℝ) 1, IsWall j N P (V s) o edge (g s))
    (hV0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ P, V s m ≠ 0) {C : Set U} (hC : IsCompact C) (hCP : C ⊆ P) :
    ∃ (P' : Set U) (Θ : Room → R3 × R3) (O : Set Room) (D : Bool → ℝ → R3 → R3) (B : Bool → Set W),
      C ⊆ P' ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ C, D true s m = V s m) ∧
        (∀ s m, D false s m = -D true s m) ∧
          (∀ b, IsFan j N P' Θ O (D b) o (edgePart edge b) g) ∧
            (∀ b, IsBlock o (D b) (edgePart edge b) g Θ O C (B b)) ∧
              Disjoint (B false) (B true) := by
  obtain ⟨P', Θ, O, D, hCP', -, hCO, hDV, h1, h2⟩ := exists_isFan hj hP hg hV hwall hV0 hC hCP
  have he := (hwall 0 (left_mem_Icc.2 zero_le_one)).isBoundary.2.1
  obtain ⟨G₁, G₂, hG₁, hG₂, hCG₁, hCG₂, hG⟩ := SeparatedNhds.of_isCompact_isCompact
    (hC.image (he.continuous.comp continuous_inl)) (hC.image (he.continuous.comp continuous_inr))
    (disjoint_left.2 (by
      rintro _ ⟨m, -, rfl⟩ ⟨m', -, h⟩
      exact absurd (he.injective h) Sum.inr_ne_inl))
  obtain ⟨B₁, hB₁, h3⟩ := h1.exists_isBlock hC hCP' hCO hG₁ fun m hm => hCG₁ ⟨m, hm, rfl⟩
  obtain ⟨B₂, hB₂, h4⟩ := h2.exists_isBlock hC hCP' hCO hG₂ fun m hm => hCG₂ ⟨m, hm, rfl⟩
  refine ⟨P', Θ, O, fun b => if b then D else fun s m => -D s m, fun b => if b then B₁ else B₂,
    hCP', fun s hs m hm => hDV s hs m (hCP' hm), fun s m => rfl, ?_, ?_,
    (hG.mono hB₁ hB₂).symm⟩
  · rintro (_ | _)
    exacts [h2, h1]
  · rintro (_ | _)
    exacts [h4, h3]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [T2Space W] in
/-- **Near the rim** the chain meets the surface only near its edges. -/
theorem eventually_mem_of_hit (hj : IsCore j N) {P : Set U} {g : ℝ → W → Room} {V : ℝ → U → R3}
    {edge : U ⊕ U → W} (hg : Continuous fun q : ℝ × W => g q.1 q.2)
    (hwall : ∀ s ∈ Icc (0 : ℝ) 1, IsWall j N P (V s) o edge (g s)) (hf : Continuous f) {Y : Set W}
    (hY : IsCompact Y) {p₀ : S} {m : U} (hmP : m ∈ P) (hm : j m = f p₀) {B : Bool → Set W}
    (hB : ∀ b, B b ∈ 𝓝 (edgePart edge b m)) :
    ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ Y, f p = g s w → ∃ b, w ∈ interior (B b) := by
  have h1 := (isCompact_Icc.prod hY).eventually_forall_of_forall_eventually (x₀ := p₀)
    (K := Icc (0 : ℝ) 1 ×ˢ Y) (P := fun p x => f p = g x.1 x.2 → ∃ b, x.2 ∈ interior (B b))
    fun x hx => ?_
  · filter_upwards [h1] with p hp s hs w hw using hp (s, w) ⟨hs, hw⟩
  by_cases h2 : f p₀ = g x.1 x.2
  · obtain ⟨m', h3⟩ := (hwall x.1 hx.1).mem_range x.2 (h2 ▸ ⟨m, hmP, hm⟩)
    have h4 := (hwall x.1 hx.1).apply_edge m'
    rw [h3, ← h2, ← hm] at h4
    have h5 := hj.isEmbedding.injective h4
    have h6 : ∃ b, edgePart edge b m = x.2 := by
      rcases m' with m' | m'
      exacts [⟨true, by rw [h5]; exact h3⟩, ⟨false, by rw [h5]; exact h3⟩]
    obtain ⟨b, h6⟩ := h6
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually
      (isOpen_interior.mem_nhds (h6 ▸ mem_interior_iff_mem_nhds.2 (hB b) :
        (p₀, x).2.2 ∈ interior (B b)))] with z hz _ using ⟨b, hz⟩
  · filter_upwards [(isOpen_ne_fun (hf.comp continuous_fst) (hg.comp continuous_snd)).mem_nhds
      (x := (p₀, x)) h2] with z hz h3 using absurd h3 hz

/-- Boundary circles have disjoint neighbourhoods in which zeros can be counted. -/
theorem IsRim.exists_pairwise_disjoint {m : ℕ} {γ : Fin m → ℝ → S}
    {c : Fin m → ℝ → U} (hγ : IsRim j K f γ c) :
    (∀ k, InjOn (γ k) (Ico 0 1)) ∧ ∃ G : Fin m → Set S, (∀ k, IsOpen (G k)) ∧
      (∀ k, range (γ k) ⊆ G k) ∧ Pairwise (Disjoint on G) := by
  have h1 : ∀ k t l s, t ∈ Ico (0 : ℝ) 1 → s ∈ Ico (0 : ℝ) 1 → γ k t = γ l s → (k, t) = (l, s) :=
    fun k t l s ht hs h => (hγ.existsUnique _ (hγ.mem k t) ⟨_, hγ.apply_eq k t⟩).unique ⟨ht, rfl⟩
      ⟨hs, h.symm⟩
  have h2 : ∀ k t, γ k (Int.fract t) = γ k t := fun k t => by
    rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
    exact (hγ.periodic k).sub_int_mul_eq _
  have h3 : ∀ k, IsCompact (range (γ k)) := fun k =>
    (hγ.periodic k).compact_of_continuous one_ne_zero (hγ.contMDiff k).continuous
  refine ⟨fun k t ht s hs h => congrArg Prod.snd (h1 k t k s ht hs h), ?_⟩
  have h4 : Pairwise (Disjoint on fun k => 𝓝ˢ (range (γ k))) := fun k l hkl => by
    refine separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (h3 k) (h3 l) ?_)
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    rw [← h2 l, ← h2 k] at hs
    exact hkl (congrArg Prod.fst (h1 _ _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hs.symm))
  obtain ⟨G, hG, hGd⟩ := h4.exists_mem_filter_of_disjoint
  exact ⟨fun k => interior (G k), fun k => isOpen_interior, fun k =>
    subset_interior_iff_mem_nhdsSet.2 (hG k), hGd.mono fun k l h =>
      h.mono interior_subset interior_subset⟩

/-- **The rim**: the number of hits changes by the turns of the chain about the boundary of the
surface. -/
theorem sub_eq_neg_sum_of_rim [CompactSpace S] [Nonempty ((𝓡∂ 4).interior W)] {P : Set U}
    {D : Bool → ℝ → R3 → R3} {e : Bool → U → W} {g : ℝ → W → Room} {Θ : Room → R3 × R3}
    {O : Set Room} {C : Set U} {B : Bool → Set W} (hK : IsClopen K)
    (hB : ∀ b, IsBlock o (D b) (e b) g Θ O C (B b)) (h : ∀ b, IsFan j N P Θ O (D b) o (e b) g)
    (hBd : Disjoint (B false) (B true)) (hD : ∀ s m, D false s m = -D true s m)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f) {Ω : Set S} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hΩO : MapsTo f Ω O)
    (hin : ∀ p ∈ Ω, p ∈ (𝓡∂ 2).interior S → ∀ b, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ B b,
      Θ (f p) = blend Θ (D b) g x.1.1 x.1.2 x.2 →
        x.2 ∈ interior (B b) ∩ (𝓡∂ 4).interior W ∧ x.1.1 ≠ 0 ∧ x.1.1 ≠ 1)
    (hhit : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, f p = g s w → ∃ b, w ∈ interior (B b))
    (hne : ∀ p ∈ Ω, p ∈ (𝓡∂ 2).interior S → cross (Θ (f p)).2 (D true 0 (Θ (f p)).1) ≠ 0)
    (hon : ∀ p ∈ Ω, ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, D b s (Θ (f p)).1 ≠ 0 ∧ ∀ l > 0,
      D b s (Θ (f p)).1 = l • (Θ (f p)).2 → ∃ w ∈ interior (B b) ∩ (𝓡∂ 4).interior W,
        sheetCoord Θ (D b 0) (g 0 w) = stacked (l⁻¹, (Θ (f p)).1))
    {m : ℕ} {γ : Fin m → ℝ → S} {c : Fin m → ℝ → U} (hγ : IsRim j K f γ c)
    (hγΩ : ∀ k t, γ k t ∈ Ω) {T : Fin m → ℝ → R3}
    (hT : ∀ k t, Tendsto (fun q => direction (Θ (f q)).2) (𝓝[(𝓡∂ 2).interior S] γ k t)
      (𝓝 (direction (T k t)))) {w : Fin m → ℤ}
    (hw : ∀ k, HasTurns (T k) (fun t => D true 0 (Θ (f (γ k t))).1)
      (fun t => D true 1 (Θ (f (γ k t))).1) (w k))
    (hint : ∀ p ∈ K ∩ (𝓡∂ 2).interior S, f p ∉ range j)
    (hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ (𝓡∂ 4).boundary W, g s w ∈ range j)
    (hbd : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, f p ∈ range j ∨ ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, f p ≠ g s w)
    {Y : Set W} (hY : IsCompact Y)
    (hgY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w, f p = g s w → w ∈ Y) {κ κ'}
    (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) (hκ' : IsInsideAtlas o κ')
    {n₀ n₁ : ℤ}
    (h₀ : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g 0 r.2) n₀)
    (h₁ : HasZeroNumber (fun r => (κ r.1).prod (κ' r.2)) {r | (r.1 : S) ∈ K}
      (fun r => f r.1 - g 1 r.2) n₁) : n₁ = n₀ - ∑ k, w k := by
  obtain ⟨hi, G, hG, hγG, hGd⟩ := hγ.exists_pairwise_disjoint
  -- thin neighbourhoods of the boundary circles
  choose A hAG hA hγA hAb hAn using fun k => exists_isOpen_hasZeroNumber (hγ.contMDiff k)
    (hγ.periodic k) (fun t => (hγ.mem k t).2) (hγ.speed_pos k) (hi k) ((hG k).inter hΩ)
    (subset_inter (hγG k) (range_subset_iff.2 (hγΩ k)))
  have hγc : ∀ k, IsCompact (range (γ k)) := fun k =>
    (hγ.periodic k).compact_of_continuous one_ne_zero (hγ.contMDiff k).continuous
  choose L hL hγL hLA using fun k => exists_compact_between (hγc k) (hA k) (hγA k)
  obtain ⟨β, hβ1, hβ0, hβ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 2) (n := ⊤)
    (s := ⋃ k, range (γ k)) (t := ⋃ k, L k) (isCompact_iUnion hγc).isClosed
    (iUnion_subset fun k => (hγL k).trans (interior_mono (subset_iUnion L k)))
  have hAΩ : ⋃ k, A k ⊆ Ω := iUnion_subset fun k => (hAG k).trans inter_subset_right
  have hrim : ∀ k, ∀ p ∈ A k, p ∈ (𝓡∂ 2).boundary S → ∃ t, γ k t = p := fun k p hp hpb =>
    hAb k ⟨hp, hpb⟩
  -- the field of the chain across the surface
  have hF : Continuous fun p => Θ (f p) := (h true).isTube.contDiff.continuous.comp hf.continuous
  have hDc : ∀ {σ : S → ℝ}, Continuous σ → Continuous fun p => D true (σ p) (Θ (f p)).1 :=
    fun hσ => (h true).contDiff.continuous.comp (hσ.prodMk hF.fst)
  have hdir : ∀ p ∈ Ω, p ∈ (𝓡∂ 2).interior S → Tendsto (fun q => direction (Θ (f q)).2)
      (𝓝[(𝓡∂ 2).interior S] p) (𝓝 (direction (Θ (f p)).2)) := fun p hp hpi => by
    have h2 := (cross_ne_zero_iff.1 (hne p hp hpi)).1
    exact ((hF.snd.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h2)).smul
      hF.snd.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hTv : ∀ k t, cross (T k t) (D true 0 (Θ (f (γ k t))).1) ≠ 0 := fun k t => by
    obtain ⟨θ, -, -, h2⟩ := hw k
    exact cross_ne_zero_iff.2 (normalPart_ne_zero_of_indep (h2 t).1)
  obtain ⟨z, hzc, hz⟩ := exists_continuousOn_normalCoord (Ω := ⋃ k, A k)
    (𝓡∂ 2).dense_interior (hDc continuous_const) (hDc β.contMDiff.continuous)
    (a := fun p => (Θ (f p)).2) fun p hp => by
      by_cases hpi : p ∈ (𝓡∂ 2).interior S
      · exact ⟨_, hne p (hAΩ hp) hpi, hdir p (hAΩ hp) hpi⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
        obtain ⟨t, rfl⟩ := hrim k p hk (((𝓡∂ 2).compl_interior (M := S)).subset hpi)
        exact ⟨_, hTv k t, hT k t⟩
  have hβr : ∀ k t, ∀ᶠ q in 𝓝 (γ k t), β q = 1 := fun k t =>
    eventually_nhdsSet_iff_forall.1 hβ1 _ (mem_iUnion.2 ⟨k, t, rfl⟩)
  have hzw : ∀ k, HasWinding (fun t => z (γ k t)) 1 (w k) := fun k => by
    convert (hw k).hasWinding using 2 with t
    rw [hz _ _ (hTv k t) (hT k t), (hβr k t).self_of_nhds]
  have hz1 : ∀ k, ∀ p ∈ A k \ L k, z p = 1 := fun k p hp => by
    have hpi : p ∈ (𝓡∂ 2).interior S := by
      by_contra hpi
      obtain ⟨t, rfl⟩ := hrim k p hp.1 (((𝓡∂ 2).compl_interior (M := S)).subset hpi)
      exact hp.2 (interior_subset (hγL k ⟨t, rfl⟩))
    have hpΩ := hAΩ (mem_iUnion.2 ⟨k, hp.1⟩)
    have h2 := cross_ne_zero_iff.1 (hne p hpΩ hpi)
    rw [hz _ _ (hne p hpΩ hpi) (hdir p hpΩ hpi), hβ0 p fun h3 => ?_, div_self]
    · rw [normalCoord_self h2.1]
      exact Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 h2.2))
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h3
      rcases eq_or_ne k l with rfl | hkl
      · exact hp.2 hl
      · exact disjoint_left.1 (hGd hkl) (hAG k hp.1).1 (hAG l (hLA l hl)).1
  have hzn : HasZeroNumber κ {p | (p : S) ∈ ⋃ k, A k} (fun p => !₂[(z p).re, (z p).im])
      (∑ k, w k) := by
    have h2 := hκ.isOrientedAtlas.hasZeroNumber_iUnion (V := fun k => {p | (p : S) ∈ A k})
      (fun k l hkl => disjoint_left.2 fun p hp hp' =>
        disjoint_left.1 (hGd hkl) (hAG k hp).1 (hAG l hp').1)
      fun k => hAn k κ hκ z (L k) (w k) (hzc.mono (subset_iUnion A k)) (hL k) (hLA k) (hz1 k)
        (hzw k)
    convert h2 using 1
    ext p
    simp only [mem_iUnion, mem_ofPred_eq]
  -- the numbers of hits
  have h2 := hasZeroNumber_chosen hK.isOpen hK.isClosed.isCompact hf.continuous
    (h true).contMDiff.continuous hint hedge β.contMDiff.continuous hβ01 (fun p hp =>
      (hbd p hp).imp_left fun h2 => ?_) hY hgY hκ hκ' h₁
  · refine eq_sub_of_isBlock hK.isOpen hB h hBd hD hf β.contMDiff hβ01 (isOpen_iUnion hA)
      (hAΩ.trans hΩK) (hΩO.mono_left hAΩ) (fun b p hp hpi => hin p (hAΩ hp) hpi b)
      (fun p hp _ => hhit p (hAΩ hp)) (isCompact_iUnion hL) (iUnion_mono hLA) hβ0 ?_
      (fun p hp => hne p (hAΩ hp)) (fun b p hp => hon p (hAΩ hp) b)
      (z := fun p => !₂[(z p).re, (z p).im]) (fun p hp hpi => ?_) ?_ hκ hκ' hzn h₀ h2
    · rintro p ⟨hp, hpb⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      obtain ⟨t, rfl⟩ := hrim k p hk hpb
      exact hβr k t
    · rw [hz _ _ (hne p (hAΩ hp) hpi) (hdir p (hAΩ hp) hpi)]
      exact exists_normalCoord_eq (hne p (hAΩ hp) hpi) _
    · exact Complex.orthonormalBasisOneI.repr.continuous.comp_continuousOn hzc
  · obtain ⟨⟨k, t⟩, ⟨-, rfl⟩, -⟩ := hγ.existsUnique p hp h2
    exact hβr k t

/-- Both fields are transverse to the curve. -/
theorem HasTurns.linearIndependent {T f g : ℝ → R3} {k : ℤ} (h : HasTurns T f g k) (t : ℝ) :
    LinearIndependent ℝ ![T t, f t] ∧ LinearIndependent ℝ ![T t, g t] := by
  obtain ⟨θ, -, -, h⟩ := h
  obtain ⟨h1, r, hr, b, h2⟩ := h t
  obtain ⟨h3, h4⟩ := normalPart_ne_zero_of_indep h1
  refine ⟨h1, (LinearIndependent.pair_iff' h3).2 fun a h5 => ?_⟩
  refine normalRot_ne_smul h3 (inner_normalPart h3 (f t)) h4 (θ t) (r⁻¹ * (a - b)) ?_
  rw [mul_smul, sub_smul, h5, h2, add_sub_cancel_right, inv_smul_smul₀ hr.ne']

/-- **The turns of the chain.** When the direction `V s` in which the chain leaves the threefold
makes `w` more turns about the boundary of the surface, the surface loses `w` hits. -/
theorem HasHits.sub_eq_neg_sum [CompactSpace S] (hj : IsCore j N) (hK : IsClopen K)
    {P : Set U} (hP : IsOpen P) {g : ℝ → W → Room} {V : ℝ → U → R3} {edge : U ⊕ U → W}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ fun q : ℝ × W => g q.1 q.2)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, R3) ∞ fun q : ℝ × U => V q.1 q.2)
    (hwall : ∀ s ∈ Icc (0 : ℝ) 1, IsWall j N P (V s) o edge (g s))
    (hV0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m ∈ P, V s m ≠ 0)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Room) ∞ f)
    (hint : ∀ p ∈ K ∩ (𝓡∂ 2).interior S, f p ∉ range j)
    (hbd : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, f p ∈ j '' P ∨
      (f p ∉ range j ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, f p ≠ g s w))
    (hhol : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, ∀ m, j m = f p → ∃ τ : R3, τ ≠ 0 ∧
      (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f p (EuclideanSpace.single 1 (1 : ℝ))) =
        (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) j m) τ ∧
      (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f p (EuclideanSpace.single 0 (1 : ℝ))) = N m τ)
    {Z : Set Room} (hZ : f '' K ⊆ interior Z) {Y : Set W} (hY : IsCompact Y)
    (hgY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, g s w ∈ Z → w ∈ Y)
    {m : ℕ} {γ : Fin m → ℝ → S} {c : Fin m → ℝ → U} (hγ : IsRim j K f γ c) {w : Fin m → ℤ}
    (hw : ∀ k, HasTurns (deriv fun t => (c k t : R3)) (fun t => V 0 (c k t)) (fun t => V 1 (c k t))
      (w k))
    {n₀ n₁ : ℤ} (h₀ : HasHits o K f (g 0) n₀) (h₁ : HasHits o K f (g 1) n₁) :
    n₁ - n₀ = -∑ k, w k := by
  obtain ⟨κ, hκ⟩ := exists_isInsideAtlas (BorderedRiemannSurface.orientation S)
  obtain ⟨κ', hκ'⟩ := exists_isInsideAtlas o
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ (𝓡∂ 4).boundary W, g s w ∈ range j := fun s hs w hw => by
    obtain ⟨m, rfl⟩ := (hwall s hs).isBoundary.2.2.1.symm.subset hw
    exact ⟨_, ((hwall s hs).apply_edge m).symm⟩
  have hgY' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w, f p = g s w → w ∈ Y := fun s hs p hp w h =>
    hgY s hs w (h ▸ interior_subset (hZ ⟨p, hp, rfl⟩))
  have hbd' : ∀ p ∈ K ∩ (𝓡∂ 2).boundary S, f p ∈ range j ∨
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, f p ≠ g s w := fun p hp =>
    (hbd p hp).imp (image_subset_range j P ·) And.right
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨k₀⟩⟩
  · -- no boundary on the threefold
    have h2 := hasZeroNumber_chosen (β := fun _ => 0) hK.isOpen hK.isClosed.isCompact hf.continuous
      hg.continuous hint hedge continuous_const (fun _ => h01) (fun p hp => .inr ?_) hY hgY' hκ hκ'
      (h₁.hasZeroNumber hκ hκ')
    · rw [HasHits.unique hK.isOpen hf.continuous.continuousOn (hg.continuous.comp
        (continuous_const.prodMk continuous_id)) ⟨κ, κ', hκ, hκ', h2⟩ h₀]
      simp
    · exact (hbd' p hp).resolve_left fun h =>
        (hγ.existsUnique p hp h).exists.elim fun q _ => hm.elim q.1
  -- the circles in the threefold
  have hc : ∀ k, Continuous (c k) := fun k => hj.isEmbedding.continuous_iff.2 (by
    rw [show j ∘ c k = f ∘ γ k from funext (hγ.apply_eq k)]
    exact hf.continuous.comp (hγ.contMDiff k).continuous)
  have hcp : ∀ k, Periodic (c k) 1 := fun k t => hj.isEmbedding.injective (by
    rw [hγ.apply_eq, hγ.apply_eq, hγ.periodic k])
  have hcC : ∀ k t, c k t ∈ ⋃ k, range (c k) := fun k t => mem_iUnion.2 ⟨k, t, rfl⟩
  have hcP : ∀ k t, c k t ∈ P := fun k t => by
    obtain ⟨m', hm', h2⟩ := (hbd _ (hγ.mem k t)).resolve_right fun h => h.1 ⟨_, hγ.apply_eq k t⟩
    rwa [hj.isEmbedding.injective ((hγ.apply_eq k t).trans h2.symm)]
  obtain ⟨P', Θ, O, D, B, hCP', hDV, hD, hfan, hB, hBd⟩ := exists_isFan_isBlock hj hP hg hV hwall
    hV0 (isCompact_iUnion fun k => (hcp k).compact_of_continuous one_ne_zero (hc k))
    (iUnion_subset fun k => range_subset_iff.2 (hcP k))
  have hcO : ∀ k t, j (c k t) ∈ O := fun k t => by
    have h2 := (hB true).mem_tube _ (mem_of_mem_nhds ((hB true).mem_nhds _ (hcC k t))) 0 h01
    rwa [((hfan true).isSheet 0 h01).apply_edge] at h2
  have hΘ : ∀ k t, (Θ (f (γ k t))).1 = c k t := fun k t => by
    rw [← hγ.apply_eq, (hfan true).isTube.apply_core _ (hcO k t)]
  have : Nonempty ((𝓡∂ 4).interior W) :=
    have : Nonempty W := ⟨edge (.inl (c k₀ 0))⟩
    (𝓡∂ 4).dense_interior.nonempty.to_subtype
  -- the directions of the circles
  have hτ : ∀ k t, ∃ τ : R3, (show Room from mfderiv (𝓡∂ 2) 𝓘(ℝ, Room) f (γ k t)
      (EuclideanSpace.single 0 (1 : ℝ))) = N (c k t) τ ∧
        ∃ l : ℝ, 0 < l ∧ deriv (fun t => (c k t : R3)) t = l • τ := fun k t => by
    obtain ⟨τ, -, h2, h3⟩ := hhol _ (hγ.mem k t) _ (hγ.apply_eq k t)
    exact ⟨τ, h3, _, hγ.speed_pos k t, ((hfan true).isTube.hasDerivAt_rim hf (hγ.contMDiff k)
      (hγ.apply_eq k) (hγ.mem k t).2 (hcO k t) h2).deriv⟩
  choose τ hτ l hl hcτ using hτ
  have hτD : ∀ k t, LinearIndependent ℝ ![τ k t, D true 0 (c k t)] ∧
      LinearIndependent ℝ ![τ k t, D true 1 (c k t)] := fun k t => by
    have h2 := (hw k).linearIndependent t
    rw [hcτ, ← hDV 0 h01 _ (hcC k t), ← hDV 1 h11 _ (hcC k t)] at h2
    have h3 : ∀ v, LinearIndependent ℝ ![l k t • τ k t, v] → LinearIndependent ℝ ![τ k t, v] :=
      fun v h => (LinearIndependent.pair_smul_smul_iff (hl k t).ne'.isUnit isUnit_one).1
        ((one_smul ℝ v).symm ▸ h)
    exact h2.imp (h3 _) (h3 _)
  have hi := hγ.exists_pairwise_disjoint.1
  have hb : ∀ k t, ∀ᶠ p in 𝓝 (γ k t), p ∈ (𝓡∂ 2).boundary S → f p ∈ range j := fun k t => by
    obtain ⟨A, -, hA, hγA, hAb, -⟩ := exists_isOpen_hasZeroNumber (hγ.contMDiff k)
      (hγ.periodic k) (fun t => (hγ.mem k t).2) (hγ.speed_pos k) (hi k) isOpen_univ (subset_univ _)
    filter_upwards [hA.mem_nhds (hγA ⟨t, rfl⟩)] with p hp hpb
    obtain ⟨s, rfl⟩ := hAb ⟨hp, hpb⟩
    exact ⟨_, hγ.apply_eq k s⟩
  -- near the circles
  have hex : ∀ {Q : S → Prop}, (∀ k t, ∀ᶠ p in 𝓝 (γ k t), Q p) →
      ∃ Ω : Set S, IsOpen Ω ∧ (∀ k t, γ k t ∈ Ω) ∧ ∀ p ∈ Ω, Q p := fun {Q} h =>
    ⟨{p | ∀ᶠ q in 𝓝 p, Q q}, isOpen_setOfPred_eventually_nhds, h,
      fun p hp => hp.self_of_nhds⟩
  obtain ⟨Ω, hΩo, hγΩ, hΩ⟩ := hex fun k t => (hK.isOpen.eventually_mem (hγ.mem k t).1).and
    ((eventually_near_rim hB hfan hD hCP' hf hK.isOpen hint (hγ.mem k t) (hcC k t) (hγ.apply_eq k t)
      (hb k t) (hτ k t) (hτD k t).1 (hτD k t).2).and (eventually_mem_of_hit hj hg.continuous hwall
        hf.continuous hY (hcP k t) (hγ.apply_eq k t) fun b => (hB b).mem_nhds _ (hcC k t)))
  have h2 := sub_eq_neg_sum_of_rim hK hB hfan hBd hD hf hΩo (fun p hp => (hΩ p hp).1)
    (fun p hp => (hΩ p hp).2.1.1) (fun p hp hpi => ((hΩ p hp).2.1.2.1 hpi).2)
    (fun p hp s hs w h => (hΩ p hp).2.2 s hs w (hgY' s hs p (hΩ p hp).1 w h) h)
    (fun p hp hpi => ((hΩ p hp).2.1.2.1 hpi).1) (fun p hp => (hΩ p hp).2.1.2.2) hγ hγΩ
    (T := fun k => deriv fun t => (c k t : R3)) ?_ (w := w) ?_
    hint hedge hbd' hY hgY' hκ hκ' (h₀.hasZeroNumber hκ hκ') (h₁.hasZeroNumber hκ hκ')
  · rw [h2, sub_sub_cancel_left]
  · intro k t V hV
    rw [hcτ, direction_smul (hl k t)] at hV
    refine mem_map.2 (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [(hfan true).isTube.eventually_direction_mem hf (hγ.mem k t).2 (hγ.apply_eq k t)
      (hcO k t) (hb k t) ((hτD k t).1.ne_zero 0) (hτ k t) hV] with p hp hpi
    exact hp.resolve_left fun h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hpi, h⟩
  · simpa only [hΘ, hDV 0 h01 _ (hcC _ _), hDV 1 h11 _ (hcC _ _)] using hw

end BareCurves
