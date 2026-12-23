/-
Maps of the rims of placed discs extended and glued.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Placed
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscStraighten
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue

/-!
# Gluing maps of discs

Two sets of placed triangles are covered by matched discs that meet only in their rims.  A bounded
injective map of the union of the rims that carries rim to rim extends disc by disc, each disc
being straightened to a triangle, and the extensions glue to a bounded bijection with a bounded
inverse.

## Main results

* `LowDimensionalTopology.Tower.HasUniqueWeights.convexHull_inter`,
  `LowDimensionalTopology.Tower.HasUniqueWeights.affineIndependent`: placed triangles.
* `LowDimensionalTopology.Tower.exists_glue_discs`: **the glued map**.

This file contains auxiliary lemmas only.
-/

open Set Finset Canon Canon.TriangleSurface Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W α : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]

/-- Placed triangles meet in the hull of their common vertices. -/
theorem HasUniqueWeights.convexHull_inter {T : Finset (Finset V)} (hT : HasUniqueWeights T)
    {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) :
    convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) ⊆
      convexHull ℝ ((s ∩ t : Finset V) : Set V) := by
  rintro z ⟨hzs, hzt⟩
  obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hzs
  obtain ⟨v, hv, hvz⟩ := mem_convexHull_iff_exists_weight.1 hzt
  obtain rfl := hT hs ht hu hv hvz.symm
  have hout : ∀ x ∈ s, x ∉ s ∩ t → u x = 0 := fun x hx hx' =>
    hv.support x fun h => hx' (Finset.mem_inter.2 ⟨hx, h⟩)
  refine mem_convexHull_iff_exists_weight.2 ⟨u, ⟨hu.nonneg, fun x hx => ?_, ?_⟩,
    sum_subset Finset.inter_subset_left fun x hx hx' => by rw [hout x hx hx', zero_smul]⟩
  · by_cases hxs : x ∈ s
    exacts [hout x hxs hx, hu.support x hxs]
  · rw [sum_subset Finset.inter_subset_left hout, hu.sum]

/-- A placed triangle is affinely independent. -/
theorem HasUniqueWeights.affineIndependent {T : Finset (Finset V)} (hT : HasUniqueWeights T)
    {t : Finset V} (ht : t ∈ T) : AffineIndependent ℝ ((↑) : t → V) := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton (↥(∅ : Finset V)) := ⟨fun a => absurd a.2 (Finset.notMem_empty _)⟩
    exact affineIndependent_of_subsingleton ℝ _
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw0 i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hw0
  classical
  obtain ⟨M, hM, hMw⟩ : ∃ M : ℝ, 0 < M ∧ ∀ j, |w j| ≤ M :=
    ⟨1 + ∑ j, |w j|, by positivity, fun j => le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ j))⟩
  have hc : (0 : ℝ) < t.card := by exact_mod_cast hne.card_pos
  -- the middle weights, moved by a small multiple of `w`
  let u : ℝ → V → ℝ := fun r x => if hx : x ∈ t then (t.card : ℝ)⁻¹ + r * w ⟨x, hx⟩ else 0
  have hsum : ∀ r, ∑ x ∈ t, u r x = 1 ∧
      ∑ x ∈ t, u r x • x = ∑ x ∈ t, (t.card : ℝ)⁻¹ • x := fun r => by
    constructor
    · rw [← Finset.sum_coe_sort t]
      simp only [u, Finset.coe_mem, dif_pos, Subtype.coe_eta, sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hw, mul_zero, add_zero]
      rw [mul_inv_cancel₀ hc.ne']
    · rw [← Finset.sum_coe_sort t, ← Finset.sum_coe_sort t (fun x => (t.card : ℝ)⁻¹ • x)]
      simp only [u, Finset.coe_mem, dif_pos, Subtype.coe_eta, add_smul, sum_add_distrib, mul_smul,
        ← Finset.smul_sum, hw0, smul_zero, add_zero]
  have hW : ∀ r, |r| * M ≤ (t.card : ℝ)⁻¹ → IsWeight t (u r) := fun r hr =>
    ⟨fun x => by
      by_cases hx : x ∈ t
      · simp only [u, dif_pos hx]
        have := abs_le.1 ((abs_mul r (w ⟨x, hx⟩)).le.trans
          ((mul_le_mul_of_nonneg_left (hMw _) (abs_nonneg r)).trans hr))
        linarith [this.1]
      · simp [u, hx],
      fun x hx => by simp [u, hx], (hsum r).1⟩
  have hpos : 0 < (t.card : ℝ)⁻¹ / M := div_pos (inv_pos.2 hc) hM
  have h := hT ht ht (hW ((t.card : ℝ)⁻¹ / M)
      (by rw [abs_of_pos hpos, div_mul_cancel₀ _ hM.ne']))
    (hW 0 (by simp [hc.le])) ((hsum _).2.trans (hsum 0).2.symm)
  have hi := congrFun h i
  simpa [u, i.2, hpos.ne'] using hi

omit [DecidableEq V] in
/-- The rim of a disc lies in it. -/
theorem iUnion_boundary_subset [DecidableEq α] (K : Finset (Finset α)) (p : α → V) :
    (⋃ e ∈ boundary K, convexHull ℝ (p '' e)) ⊆ ⋃ s ∈ K, convexHull ℝ (p '' s) := by
  refine iUnion₂_subset fun e he => ?_
  obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
  exact (convexHull_mono (image_mono (Finset.coe_subset.2 het))).trans
    (subset_biUnion_of_mem (u := fun s : Finset α => convexHull ℝ (p '' s)) ht)

/-- A disc placed by a map is straightened, and has no more triangles than there are placed. -/
theorem exists_straightened_placedDisc [FiniteDimensional ℝ V] [DecidableEq α]
    {T : Finset (Finset V)} (hT : HasUniqueWeights T) {K : Finset (Finset α)} (hK : IsDisc K)
    {p : α → V} (hp : InjOn p (TriangleSurface.vertices K : Set α))
    (hpT : ∀ s ∈ K, s.image p ∈ T) {n d : ℕ} (hn : T.card ≤ n)
    (hd : Module.finrank ℝ V ≤ d) :
    ∃ b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ), IsStraightened (3 ^ ((d + 20) * 16 ^ n)) b
      (⋃ s ∈ K, convexHull ℝ (p '' s)) (⋃ e ∈ boundary K, convexHull ℝ (p '' e)) := by
  have hv : ∀ s ∈ K, (s : Set α) ⊆ (TriangleSurface.vertices K : Set α) := fun s hs x hx =>
    TriangleSurface.mem_vertices.2 ⟨s, hs, hx⟩
  have hind : ∀ s ∈ K, AffineIndependent ℝ fun x : s => p x := fun s hs => by
    have := (hT.affineIndependent (hpT s hs)).comp_embedding
      ⟨fun x : s => (⟨p x, Finset.mem_image_of_mem p x.2⟩ : {y // y ∈ s.image p}), fun x y h =>
        Subtype.ext (hp (hv s hs x.2) (hv s hs y.2) (congrArg Subtype.val h))⟩
    exact this
  have hint : ∀ s ∈ K, ∀ t ∈ K, convexHull ℝ (p '' s) ∩ convexHull ℝ (p '' t) ⊆
      convexHull ℝ (p '' ↑(s ∩ t)) := fun s hs t ht => by
    have h := hT.convexHull_inter (hpT s hs) (hpT t ht)
    rw [Finset.coe_image, Finset.coe_image] at h
    refine h.trans (convexHull_mono ?_)
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨x', hx', e⟩ := Finset.mem_image.1 h2
    obtain rfl := hp (hv t ht hx') (hv s hs hx) e
    exact mem_image_of_mem p (Finset.mem_inter.2 ⟨hx, hx'⟩)
  obtain ⟨b, hb⟩ := exists_isStraightened_disc hK hind hint
  refine ⟨b, hb.mono (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by norm_num) ?_)))⟩
  refine le_trans (Finset.card_le_card_of_injOn (fun s => s.image p) hpT fun s hs t ht h => ?_) hn
  ext x
  constructor <;> intro hx
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1
      ((congrArg (p x ∈ ·) h).mp (Finset.mem_image_of_mem p hx))
    rwa [← hp (hv t ht hy) (hv s hs hx) hyx]
  · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1
      ((congrArg (p x ∈ ·) h).mpr (Finset.mem_image_of_mem p hx))
    rwa [← hp (hv s hs hy) (hv t ht hx) hyx]

/-- Discs that meet only in rims. -/
theorem inter_subset_rim [DecidableEq α] {T : Finset (Finset V)} (hT : HasUniqueWeights T)
    {K L : Finset (Finset α)} {p : α → V} (hK : ∀ s ∈ K, s.image p ∈ T)
    (hL : ∀ s ∈ L, s.image p ∈ T)
    (hmeet : ∀ s ∈ K, ∀ t ∈ L, (s.image p ∩ t.image p).Nonempty →
      ∃ e ∈ boundary K, s.image p ∩ t.image p ⊆ e.image p) :
    (⋃ s ∈ K, convexHull ℝ (p '' s)) ∩ (⋃ s ∈ L, convexHull ℝ (p '' s)) ⊆
      ⋃ e ∈ boundary K, convexHull ℝ (p '' e) := by
  rintro z ⟨hz, hz'⟩
  simp only [mem_iUnion₂] at hz hz' ⊢
  obtain ⟨s, hs, hzs⟩ := hz
  obtain ⟨t, ht, hzt⟩ := hz'
  rw [← Finset.coe_image] at hzs hzt
  have hz := hT.convexHull_inter (hK s hs) (hL t ht) ⟨hzs, hzt⟩
  obtain ⟨e, he, hsub⟩ := hmeet s hs t ht
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, hz⟩))
  refine ⟨e, he, ?_⟩
  rw [← Finset.coe_image]
  exact convexHull_mono (Finset.coe_subset.2 hsub) hz

/-- The pieces of a glued map and of its inverse. -/
theorem gluedDiscs_bounds {n N d l : ℕ} :
    let B := 3 * (3 ^ ((d + 20) * 16 ^ n)) ^ 4 * N
    l * B ≤ iteratedExp 28 (n + N + d + l + 10) ∧
      n * 3 ^ (d * (l * B) ^ 2) ≤ iteratedExp 28 (n + N + d + l + 10) := by
  intro B
  set x := n + N + d + l + 10 with hx
  have hx0 : 0 < x := by omega
  have hbase : ∀ {a}, a ≤ 2 * x → a ≤ iteratedExp 1 x := fun {a} ha => by
    have := two_mul_iteratedExp_le 0 hx0
    rw [iteratedExp_zero] at this
    exact ha.trans this
  have up : ∀ {a i j}, a ≤ iteratedExp i x → i ≤ j → a ≤ iteratedExp j x := fun ha hij =>
    ha.trans (iteratedExp_le_iteratedExp hij le_rfl)
  have h16 : 16 ^ n ≤ iteratedExp 4 x :=
    iteratedExp_pow_le hx0 (hbase (by omega)) (hbase (by omega))
  have h₁ : (d + 20) * 16 ^ n ≤ iteratedExp 6 x :=
    iteratedExp_mul_le hx0 (up (hbase (by omega)) (by norm_num)) h16
  have hK : 3 ^ ((d + 20) * 16 ^ n) ≤ iteratedExp 9 x :=
    iteratedExp_pow_le hx0 (up (hbase (by omega)) (by norm_num)) h₁
  have hK4 : (3 ^ ((d + 20) * 16 ^ n)) ^ 4 ≤ iteratedExp 12 x :=
    iteratedExp_pow_le hx0 hK (up (hbase (by omega)) (by norm_num))
  have h3K : 3 * (3 ^ ((d + 20) * 16 ^ n)) ^ 4 ≤ iteratedExp 14 x :=
    iteratedExp_mul_le hx0 (up (hbase (by omega)) (by norm_num)) hK4
  have hB : B ≤ iteratedExp 16 x :=
    iteratedExp_mul_le hx0 h3K (up (hbase (by omega)) (by norm_num))
  have hlB : l * B ≤ iteratedExp 18 x :=
    iteratedExp_mul_le hx0 (up (hbase (by omega)) (by norm_num)) hB
  have hsq : d * (l * B) ^ 2 ≤ iteratedExp 23 x :=
    iteratedExp_mul_le hx0 (up (hbase (by omega)) (by norm_num))
      (iteratedExp_pow_le hx0 hlB (up (hbase (by omega)) (by norm_num)))
  exact ⟨up hlB (by norm_num), iteratedExp_mul_le hx0 (up (hbase (by omega)) (by norm_num))
    (iteratedExp_pow_le hx0 (up (hbase (by omega)) (by norm_num)) hsq)⟩

/-- **The glued map.**  Matched placed discs that meet only in rims, and a bounded injective map
of the rims carrying rim to rim: it extends to a bounded bijection with a bounded inverse. -/
theorem exists_glue_discs {β : Type*} [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DecidableEq W] [DecidableEq α] [DecidableEq β]
    {T : Finset (Finset V)} {R : Finset (Finset W)} (hT : HasUniqueWeights T)
    (hR : HasUniqueWeights R) {l : ℕ} {K : Fin l → Finset (Finset α)}
    {D : Fin l → Finset (Finset β)} {p : α → V} {q : β → W}
    (hK : ∀ i, IsDisc (K i)) (hD : ∀ i, IsDisc (D i))
    (hp : ∀ i, InjOn p (TriangleSurface.vertices (K i) : Set α))
    (hq : ∀ i, InjOn q (TriangleSurface.vertices (D i) : Set β))
    (hpT : ∀ i, ∀ s ∈ K i, s.image p ∈ T) (hqR : ∀ i, ∀ s ∈ D i, s.image q ∈ R)
    (hcovT : ∀ t ∈ T, ∃ i, ∃ s ∈ K i, s.image p = t)
    (hcovR : ∀ t ∈ R, ∃ i, ∃ s ∈ D i, s.image q = t)
    (hmeetT : ∀ i j, i ≠ j → ∀ s ∈ K i, ∀ t ∈ K j, (s.image p ∩ t.image p).Nonempty →
      ∃ e ∈ boundary (K i), s.image p ∩ t.image p ⊆ e.image p)
    (hmeetR : ∀ i j, i ≠ j → ∀ s ∈ D i, ∀ t ∈ D j, (s.image q ∩ t.image q).Nonempty →
      ∃ e ∈ boundary (D i), s.image q ∩ t.image q ⊆ e.image q)
    {g : V → W} {N d n : ℕ} (hn : T.card ≤ n ∧ R.card ≤ n)
    (hd : Module.finrank ℝ V ≤ d ∧ Module.finrank ℝ W ≤ d)
    (hg : HasPiecesOn N g (⋃ i, ⋃ e ∈ boundary (K i), convexHull ℝ (p '' e)))
    (hgc : ContinuousOn g (⋃ i, ⋃ e ∈ boundary (K i), convexHull ℝ (p '' e)))
    (hgi : InjOn g (⋃ i, ⋃ e ∈ boundary (K i), convexHull ℝ (p '' e)))
    (hgr : ∀ i, g '' (⋃ e ∈ boundary (K i), convexHull ℝ (p '' e)) =
      ⋃ e ∈ boundary (D i), convexHull ℝ (q '' e)) :
    ∃ G : V → W,
      HasPiecesOn (iteratedExp 28 (n + N + d + l + 10)) G (⋃ t ∈ T, convexHull ℝ (t : Set V)) ∧
      ContinuousOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) ∧
      BijOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) (⋃ t ∈ R, convexHull ℝ (t : Set W)) ∧
      EqOn G g (⋃ i, ⋃ e ∈ boundary (K i), convexHull ℝ (p '' e)) ∧
      (∀ i, G '' (⋃ s ∈ K i, convexHull ℝ (p '' s)) = ⋃ s ∈ D i, convexHull ℝ (q '' s)) ∧
      HasPiecesOn (iteratedExp 28 (n + N + d + l + 10))
        (Function.invFunOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)))
        (⋃ t ∈ R, convexHull ℝ (t : Set W)) := by
  classical
  set P : Fin l → Set V := fun i => ⋃ s ∈ K i, convexHull ℝ (p '' s) with hPdef
  set Q : Fin l → Set W := fun i => ⋃ s ∈ D i, convexHull ℝ (q '' s) with hQdef
  set B : Fin l → Set V := fun i => ⋃ e ∈ boundary (K i), convexHull ℝ (p '' e) with hBdef
  set B' : Fin l → Set W := fun i => ⋃ e ∈ boundary (D i), convexHull ℝ (q '' e) with hB'def
  have hPT : ⋃ i, P i = ⋃ t ∈ T, convexHull ℝ (t : Set V) := by
    refine Subset.antisymm (iUnion_subset fun i => iUnion₂_subset fun s hs => ?_)
      (iUnion₂_subset fun t ht => ?_)
    · rw [← Finset.coe_image]
      exact subset_biUnion_of_mem (u := fun t : Finset V => convexHull ℝ (t : Set V)) (hpT i s hs)
    · obtain ⟨i, s, hs, rfl⟩ := hcovT t ht
      rw [Finset.coe_image]
      exact subset_iUnion_of_subset i (subset_iUnion₂_of_subset s hs Subset.rfl)
  have hQR : ⋃ i, Q i = ⋃ t ∈ R, convexHull ℝ (t : Set W) := by
    refine Subset.antisymm (iUnion_subset fun i => iUnion₂_subset fun s hs => ?_)
      (iUnion₂_subset fun t ht => ?_)
    · rw [← Finset.coe_image]
      exact subset_biUnion_of_mem (u := fun t : Finset W => convexHull ℝ (t : Set W)) (hqR i s hs)
    · obtain ⟨i, s, hs, rfl⟩ := hcovR t ht
      rw [Finset.coe_image]
      exact subset_iUnion_of_subset i (subset_iUnion₂_of_subset s hs Subset.rfl)
  have hBP : ∀ i, B i ⊆ P i := fun i => iUnion_boundary_subset (K i) p
  have hBU : ∀ i, B i ⊆ ⋃ j, B j := subset_iUnion B
  have hPP : ∀ i j, i ≠ j → P i ∩ P j ⊆ B i := fun i j hij =>
    inter_subset_rim hT (hpT i) (hpT j) (hmeetT i j hij)
  have hQQ : ∀ i j, i ≠ j → Q i ∩ Q j ⊆ B' i := fun i j hij =>
    inter_subset_rim hR (hqR i) (hqR j) (hmeetR i j hij)
  set M := 3 * (3 ^ ((d + 20) * 16 ^ n)) ^ 4 * N with hM
  have hcell : ∀ i, ∃ f, HasPiecesOn M f (P i) ∧ ContinuousOn f (P i) ∧ BijOn f (P i) (Q i) ∧
      EqOn f g (B i) := fun i => by
    obtain ⟨b, hb⟩ := exists_straightened_placedDisc hT (hK i) (hp i) (hpT i) hn.1 hd.1
    obtain ⟨b', hb'⟩ := exists_straightened_placedDisc hR (hD i) (hq i) (hqR i) hn.2 hd.2
    obtain ⟨f, h₁, h₂, h₃, h₄⟩ := hb.exists_extension hb' (hg.mono_set (hBU i))
      (hgc.mono (hBU i)) (hgr i ▸ (hgi.mono (hBU i)).bijOn_image)
    exact ⟨f, by rwa [Fintype.card_fin] at h₁, h₂, h₃, h₄⟩
  choose f hfK hfc hfb hfg using hcell
  let G : V → W := fun x => if h : ∃ i, x ∈ P i then f h.choose x else g x
  have hG : ∀ i, EqOn G (f i) (P i) := fun i x hx => by
    have h : ∃ i, x ∈ P i := ⟨i, hx⟩
    simp only [G, dif_pos h]
    obtain rfl | hne := eq_or_ne h.choose i
    · rfl
    · rw [hfg _ (hPP _ _ hne ⟨h.choose_spec, hx⟩), hfg i (hPP _ _ hne.symm ⟨hx, h.choose_spec⟩)]
  have himg : ∀ i, G '' P i = Q i := fun i => by rw [(hG i).image_eq, (hfb i).image_eq]
  have hcl : ∀ i, IsClosed (P i) := fun i => (K i).finite_toSet.isClosed_biUnion fun s _ =>
    ((s.finite_toSet.image p).isCompact_convexHull ℝ).isClosed
  have hpieces : HasPiecesOn (l * M) G (⋃ i, P i) :=
    HasPiecesOn.iUnion fun i => (hfK i).congr (hG i).symm
  have hcont : ContinuousOn G (⋃ i, P i) :=
    (locallyFinite_of_finite P).continuousOn_iUnion hcl fun i => (hfc i).congr (hG i)
  -- a value on a rim is taken only there, and as the map of the rims
  have hrim : ∀ i, ∀ x ∈ P i, f i x ∈ B' i → x ∈ B i ∧ f i x = g x := fun i x hx hxB => by
    obtain ⟨a, ha, hax⟩ : f i x ∈ g '' B i := (hgr i).symm ▸ (show f i x ∈ B' i from hxB)
    obtain rfl := (hfb i).injOn (hBP i ha) hx ((hfg i ha).trans hax)
    exact ⟨ha, hfg i ha⟩
  have hinj : InjOn G (⋃ i, P i) := by
    intro x hx y hy e
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [hG i hi, hG j hj] at e
    obtain rfl | hne := eq_or_ne i j
    · exact (hfb i).injOn hi hj e
    obtain ⟨hxB, hxg⟩ := hrim i x hi (hQQ i j hne ⟨(hfb i).mapsTo hi, e ▸ (hfb j).mapsTo hj⟩)
    obtain ⟨hyB, hyg⟩ := hrim j y hj (hQQ j i hne.symm ⟨(hfb j).mapsTo hj, e ▸ (hfb i).mapsTo hi⟩)
    exact hgi (hBU i hxB) (hBU j hyB) (by rw [← hxg, ← hyg, e])
  have himgU : G '' (⋃ i, P i) = ⋃ i, Q i := by rw [image_iUnion, iUnion_congr himg]
  obtain ⟨hb₁, hb₂⟩ := gluedDiscs_bounds (n := n) (N := N) (d := d) (l := l)
  rw [← hPT, ← hQR]
  refine ⟨G, hpieces.mono hb₁, hcont, himgU ▸ hinj.bijOn_image, fun x hx => ?_, himg, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hG i (hBP i hi), hfg i hi]
  · let c : Fin T.card → Set V := fun j => convexHull ℝ ((T.equivFin.symm j : Finset V) : Set V)
    have hc : ⋃ j, c j = ⋃ i, P i := by
      rw [hPT]
      ext z
      simp only [mem_iUnion]
      refine ⟨fun ⟨j, hz⟩ => ⟨_, (T.equivFin.symm j).2, hz⟩,
        fun ⟨t, ht, hz⟩ => ⟨T.equivFin ⟨t, ht⟩, ?_⟩⟩
      simpa [c] using hz
    have h := HasPiecesOn.invFunOn (P := c) (fun _ => convex_convexHull ℝ _) (hc ▸ hpieces)
      (fun j => hcont.mono (hc ▸ subset_iUnion c j)) (hc ▸ hinj)
    rw [hc, himgU] at h
    refine h.mono (le_trans ?_ hb₂)
    exact Nat.mul_le_mul hn.1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hd.2 le_rfl))

end LowDimensionalTopology.Tower
