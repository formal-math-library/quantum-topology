/-
Critical connections along a path of meetings.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarGauge
import Canon.InstantonFloer.Closed.Proofs.Casson.LevelTwist
import Canon.InstantonFloer.Closed.Proofs.Casson.RealiseSides
import Canon.InstantonFloer.Closed.Proofs.Casson.SlabMatch
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.GaugeTaper
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistWord

/-!
# Critical connections along a path of meetings

A path of meetings of the two handlebodies after twists, which ends at the trivial meeting with
times zero, is realised by a continuous path of connections, critical for the layers with the
times, which ends at the trivial connection.  Above the layers the connections of the second side
are joined to those of the first by gauge transformations tapered to `1`.

* `FarTopology.InstantonClosed.Casson.CollarLayers.isLayerCritical_of_eqOn`: gluing.
* `FarTopology.InstantonClosed.Casson.CollarLayers.levelTuple_eq_layerWord`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.levelTuple_eq_restriction_of_flat`: levels.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_slabGauge`: the two sides match.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_criticalFamily`: the path.
-/

noncomputable section

open Set Metric Filter Topology InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {g N : ℕ} (C : CollarLayers o g)
  {o' : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o')

/-- **Gluing.**  A connection which below the height `h'` is one critical there and above a lower
height is flat, both heights above all layers, is critical. -/
theorem isLayerCritical_of_eqOn (T : Fin N → TwistCurve g) (s : Fin N → ℝ) {h h' : ℝ}
    (h0 : 0 ≤ h) (hN : 2 * (N : ℝ) - 1 / 2 ≤ h) (hh : h < h') {A B : Form M}
    (hA : IsConnection A) (hB : IsConnection B) {ν : Fin N → Form M}
    (hν : ∀ k : Fin N,
      IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (ν k))
    (heq : ∀ x ∈ C.below h', ∀ a, starCurvature e A a x + ∑ k, s k • ν k a x = 0)
    (hAB : ∀ x ∈ C.below h', ∀ a, B a x = A a x)
    (hflat : ∀ x ∈ C.above h, ∀ a, starCurvature e B a x = 0) :
    C.IsLayerCritical e T s B := by
  choose n idx χ σ r hr hr0 hχ hσ hσs hint hgrad using fun k : Fin N =>
    (C.isLayer_layerMap e (T k) (layerHeight k)).datum.exists_isGradient_gradientForm (e := e)
  refine ⟨hB, _, fun k => hgrad k B hB, fun a x => ?_⟩
  have hle : ∀ k : Fin N, layerHeight k + 1 / 2 ≤ h := fun k => by
    have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    simp only [layerHeight]
    linarith
  by_cases hx : x ∈ C.below h'
  · rw [starCurvature_congr_germ e (fun a' => eventually_of_mem
      ((C.isOpen_below (h0.trans_lt hh)).mem_nhds hx) fun y hy => hAB y hy a') a]
    refine (congrArg (starCurvature e A a x + ·) (Finset.sum_congr rfl fun k _ => ?_)).trans
      (heq x hx a)
    have hl := C.isLayer_layerMap e (T k) (layerHeight k)
    by_cases hy : x ∈ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2))
    · obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hy
      have ht1 : ‖t.2‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 ht) (by norm_num)
      rw [hl.gradient_apply hB (hgrad k B hB) ht1, hl.gradient_apply hA (hν k) ht1]
      refine congrArg (fun q => s k • _ • imPart q) (holonomy_congr_alongCurve e fun r => ?_)
      have hz : C.layerMap e (T k) (layerHeight k) (t.1 + r, t.2) ∈ C.below h' := by
        obtain ⟨q, h'', he, hh''⟩ := C.exists_height_of_mem e (T k) (layerHeight k)
          (mem_image_of_mem _ (show ((t.1 + r, t.2) : ℝ × EuclideanSpace ℝ (Fin 2)) ∈
            univ ×ˢ closedBall 0 (1 / 2) from ⟨mem_univ _, ht⟩))
        rw [he, C.collar_mem_below (h0.trans_lt hh)]
        linarith [hh''.2, hle k]
      simp only [alongCurve, hAB _ hz]
    · rw [hl.gradient_eq_zero hB (hgrad k B hB) hy, hl.gradient_eq_zero hA (hν k) hy]
  · have hx' : x ∈ C.above h := fun hm => hx (hm.imp id fun hm =>
      image_mono (prod_mono subset_rfl fun _ hr => hr.2.trans_lt hh) hm)
    rw [hflat x hx' a, zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(C.isLayer_layerMap e (T k) _).gradient_eq_zero hB (hgrad k B hB) (fun hm => ?_) a,
      smul_zero]
    obtain ⟨q, h'', rfl, hh''⟩ := C.exists_height_of_mem e _ _ hm
    linarith [(C.collar_mem_above h0).1 hx', hle k, hh''.2]

variable [NeZero g]

omit [NeZero g] in
/-- Away from the heights of the layers a solution of their equation is flat. -/
theorem starCurvature_eq_zero_of_height {T : Fin N → TwistCurve g} {s : Fin N → ℝ} {A : Form M}
    (hA : IsConnection A) {ν : Fin N → Form M}
    (hν : ∀ k : Fin N,
      IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (ν k)) {z : M}
    (heq : ∀ a, starCurvature e A a z + ∑ k, s k • ν k a z = 0)
    (hz : ∀ q h, z = C.collar (q, h) → h ∉ Icc (1 / 2) (2 * (N : ℝ) - 1 / 2)) (a : Fin 3) :
    starCurvature e A a z = 0 := by
  refine C.starCurvature_eq_zero_of_notMem hν hA heq (fun k hm => ?_) a
  obtain ⟨q, h, hq, hh⟩ := C.exists_height_of_mem e _ _ hm
  have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  simp only [layerHeight] at hh
  exact hz q h hq ⟨by linarith [hh.1], by linarith [hh.2]⟩

omit [NeZero g] in
/-- **A level above the layers of a solution of their equation** has the word of twists applied to
the values on the first side, when the solution is zero near the base line. -/
theorem levelTuple_eq_layerWord {T : Fin N → TwistCurve g} {s : Fin N → ℝ} {A : Form M}
    (hA : IsConnection A) {b : ℝ} (hb' : 0 < b) (hb : 2 * (N : ℝ) ≤ b) {ν : Fin N → Form M}
    (hν : ∀ k : Fin N,
      IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (ν k))
    (heq : ∀ z ∈ C.below b, ∀ a,
      starCurvature e A a z + ∑ k, (C.bandSign e (T k) * s k) • ν k a z = 0)
    (hline : ∀ h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, A c z = 0) {r : ℝ}
    (hr : 2 * (N : ℝ) - 1 / 2 < r) (hrb : r < b) {τU : PathTransport C.U (unitary ℍ[ℝ])}
    (hτU : IsFlatTransport e A Subtype.val τU) {τ : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, r)) τ) :
    C.levelTuple τ = layerWord T s (restriction C.leftWord (C.leftTuple τU)) := by
  have hflat : ∀ p : C.surface, ∀ᶠ z in 𝓝 (C.collar (p, 0)), ∀ a,
      starCurvature e A a z = 0 := fun p => by
    refine eventually_of_mem ((C.isOpen_below (lt_min (by norm_num : (0 : ℝ) < 1 / 4) hb')).mem_nhds
      ((C.collar_mem_below (lt_min (by norm_num) hb')).2 (lt_min (by norm_num) hb'))) fun z hz => ?_
    refine C.starCurvature_eq_zero_of_height e hA hν (heq z (hz.imp id fun h' =>
      image_mono (prod_mono subset_rfl fun x (hx : x < min (1 / 4) b) =>
        show x < b from hx.trans_le (min_le_right _ _)) h')) fun q h he hh => ?_
    rw [he, C.collar_mem_below (lt_min (by norm_num) hb')] at hz
    linarith [hh.1, min_le_left (1 / 4 : ℝ) b]
  obtain ⟨τ₀, hτ₀⟩ := exists_isFlatTransport hA
    (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop : Continuous fun p : C.surface =>
      (p, (0 : ℝ)))) hflat
  have hsgn : (fun k => C.bandSign e (T k) * (C.bandSign e (T k) * s k)) = s := funext fun k => by
    unfold bandSign; split_ifs <;> ring
  rw [← C.layerWord_levelTuple_eq hA hν (H := b) heq (fun x => hline x) hb (by norm_num) hr hb' hrb
    hτ₀ hτ, hsgn, C.levelTuple_eq_restriction_left hA hflat hτ₀ hτU]

omit [NeZero g] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **A level of a flat connection on the second side**, zero near the base line, has the values
on that side restricted along its words. -/
theorem levelTuple_eq_restriction_of_flat {B : Form M} (hB : IsConnection B)
    (hBf : ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ a, starCurvature e B a z = 0)
    (hline : ∀ h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, B c z = 0) {r : ℝ} (hr : -1 < r)
    {τV : PathTransport C.V (unitary ℍ[ℝ])} (hτV : IsFlatTransport e B Subtype.val τV)
    {τ : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e B (fun p => C.collar (p, r)) τ) :
    C.levelTuple τ = restriction C.rightWord (C.rightTuple τV) := by
  have hup : ∀ p : C.surface, ∀ᶠ z in 𝓝 (C.collar (p, 0)), ∀ a, starCurvature e B a z = 0 :=
    fun p => eventually_of_mem ((C.isOpen_heights isOpen_Ioi).mem_nhds
      (C.collar_mem_heights.2 (show (0 : ℝ) ∈ Ioi (-1) by norm_num))) fun z hz => hBf z (Or.inl hz)
  obtain ⟨τ₀, hτ₀⟩ := exists_isFlatTransport hB
    (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop : Continuous fun p : C.surface =>
      (p, (0 : ℝ)))) hup
  rw [← C.levelTuple_eq_of_flat_slab (l := -1) (r := max 0 r + 1) hB
    (fun z hz => hBf z (Or.inl (image_mono (prod_mono subset_rfl fun x hx => hx.1) hz)))
    (fun x _ => hline x) ⟨by norm_num, by linarith [le_max_left 0 r]⟩
    ⟨hr, by linarith [le_max_right 0 r]⟩ hτ₀ hτ, C.levelTuple_eq_restriction_right hB hup hτ₀ hτV]

omit [NeZero g] in
/-- **The gauge transformation of a slab.**  Above the layers a solution of their equation whose
values on the first side are carried by the word of twists to those of a flat connection on the
second side is the transform of the latter. -/
theorem exists_slabGauge (T : Fin N → TwistCurve g) (s : Fin N → ℝ) {A B : Form M}
    (hA : IsConnection A) (hB : IsConnection B) {H : ℝ} (hH : 2 * (N : ℝ) ≤ H) {ν : Fin N → Form M}
    (hν : ∀ k : Fin N,
      IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (ν k))
    (heq : ∀ z ∈ C.below (H + 4), ∀ a,
      starCurvature e A a z + ∑ k, (C.bandSign e (T k) * s k) • ν k a z = 0)
    (hBf : ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ a, starCurvature e B a z = 0)
    (hline : ∀ h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, A c z = 0 ∧ B c z = 0)
    {x y : SUTwoTuple (Fin g)}
    (hx : ∀ τ : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e A Subtype.val τ →
      C.leftTuple τ = x)
    (hy : ∀ τ : PathTransport C.V (unitary ℍ[ℝ]), IsFlatTransport e B Subtype.val τ →
      C.rightTuple τ = y)
    (hmeet : layerWord T s (restriction C.leftWord x) = restriction C.rightWord y) :
    ∃ h, IsMatchOn e (C.heights (Ioo H (H + 4))) B A h ∧ h (C.collar (C.base, H + 2)) = 1 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc : ∀ h, Continuous fun p => C.collar (p, h) := fun h =>
    C.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have : CompactSpace C.U := isCompact_iff_compactSpace.1 C.splitting.isClosed_left.isCompact
  have : CompactSpace C.V := isCompact_iff_compactSpace.1 C.splitting.isClosed_right.isCompact
  have hm : ∀ {J J' : Set ℝ}, J ⊆ J' → C.heights J ⊆ C.heights J' := fun h =>
    image_mono (prod_mono subset_rfl h)
  -- where the first connection is flat
  have hAlow : ∀ z ∈ C.below (1 / 4), ∀ a, starCurvature e A a z = 0 := fun z hz => by
    refine C.starCurvature_eq_zero_of_height e hA hν (heq z (hz.imp id fun h' =>
      hm (J' := Iio (H + 4)) (fun r (hr : r < 1 / 4) => show r < H + 4 by linarith) h'))
      fun q h he hh => ?_
    rw [he, C.collar_mem_below (by norm_num)] at hz
    linarith [hh.1]
  have hAhigh : ∀ z ∈ C.heights (Ioo H (H + 4)), ∀ a, starCurvature e A a z = 0 := fun z hz => by
    obtain ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩ := hz
    refine C.starCurvature_eq_zero_of_height e hA hν (heq _ ((C.collar_mem_below (by linarith)).2
      hr.2)) fun q h he hh => ?_
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (C.injective he)
    linarith [hr.1, hh.2]
  -- the transports
  have hopen : ∀ l r : ℝ, IsOpen (C.heights (Ioo l r)) := fun l r => C.isOpen_heights isOpen_Ioo
  have hBnhds : ∀ z ∈ C.V, ∀ᶠ z' in 𝓝 z, ∀ a, starCurvature e B a z' = 0 := fun z hz => by
    by_cases hU : z ∈ C.U
    · obtain ⟨⟨p, h⟩, ⟨-, rfl : h = 0⟩, rfl⟩ := C.inter_subset ⟨hU, hz⟩
      exact eventually_of_mem ((C.isOpen_heights isOpen_Ioi).mem_nhds (C.collar_mem_heights.2
        (show (0 : ℝ) ∈ Ioi (-1) by norm_num))) fun z' h' => hBf z' (Or.inl h')
    · exact eventually_of_mem (C.splitting.isClosed_left.isOpen_compl.mem_nhds hU) fun z' h' =>
        hBf z' (Or.inr ((C.splitting.union_eq_univ.ge (mem_univ z')).resolve_left h'))
  obtain ⟨τU, hτU⟩ := exists_isFlatTransport (X := ↥C.U) hA continuous_subtype_val fun z =>
    eventually_of_mem ((C.isOpen_below (by norm_num)).mem_nhds (Or.inl z.2)) hAlow
  obtain ⟨τV, hτV⟩ := exists_isFlatTransport (X := ↥C.V) hB continuous_subtype_val fun z =>
    hBnhds z z.2
  have hBup : ∀ (p : C.surface) (h : ℝ), -1 < h →
      ∀ᶠ z in 𝓝 (C.collar (p, h)), ∀ a, starCurvature e B a z = 0 := fun p h hh =>
    eventually_of_mem ((C.isOpen_heights isOpen_Ioi).mem_nhds
      (C.collar_mem_heights.2 (mem_Ioi.2 hh))) fun z hz => hBf z (Or.inl hz)
  obtain ⟨τ₁, hτ₁⟩ := exists_isFlatTransport hA (hc (H + 2)) fun p =>
    eventually_of_mem ((hopen H (H + 4)).mem_nhds
      (C.collar_mem_heights.2 ⟨by linarith, by linarith⟩)) hAhigh
  obtain ⟨σ₁, hσ₁⟩ := exists_isFlatTransport hB (hc (H + 2)) fun p => hBup p _ (by linarith)
  refine C.exists_slabMatch e (by linarith) (by linarith) hA hB hAhigh
    (fun z hz => hBf z (Or.inl (hm (fun r hr => show -1 < r by linarith [hr.1]) hz))) hτ₁ hσ₁ ?_
  rw [C.levelTuple_eq_layerWord e hA (b := H + 4) (by linarith) (by linarith) hν heq
    (fun h => (hline h).mono fun z hz c => (hz c).1) (by linarith) (by linarith) hτU hτ₁,
    hx τU hτU, hmeet, C.levelTuple_eq_restriction_of_flat e hB hBf
    (fun h => (hline h).mono fun z hz c => (hz c).2) (by linarith) hτV hσ₁, hy τV hτV]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A slice of a smooth family of functions of unit norm is a gauge transformation. -/
theorem mem_gaugeGroup_slice {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W}
    {f : W × M → ℍ[ℝ]} (hO : IsOpen O)
    (hf : ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f (O ×ˢ univ))
    (hn : ∀ p ∈ O ×ˢ (univ : Set M), ‖f p‖ = 1) {v : W} (hv : v ∈ O) :
    (fun z => f (v, z)) ∈ gaugeGroup M :=
  ⟨fun z => (hf.contMDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hv, trivial⟩)).comp z
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt, fun _ => hn _ ⟨hv, trivial⟩⟩

/-- **The critical family of a path of meetings.**  With `H = 2 N` the path `P` of connections is
the first family `A` below `H + 5/2` and the gauge transform by `f` of the second family `B`
above `H + 3/2`. -/
theorem exists_criticalFamily
    (hlineU : ∀ i (h : ℝ), C.leftCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1)
    (hlineV : ∀ i (h : ℝ), C.rightCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1)
    (T : Fin N → TwistCurve g) {x y : ℝ → SUTwoTuple (Fin g)} (hx : Continuous x)
    (hy : Continuous y) (hx1 : x 1 = 1) (hy1 : y 1 = 1) {u : ℝ → Fin N → ℝ} (hu : Continuous u)
    (hu1 : u 1 = 0)
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1,
      layerWord T (u t) (restriction C.leftWord (x t)) = restriction C.rightWord (y t)) :
    ∃ (A B : ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ) → Form M)
      (O : Set (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)))
      (f : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) × M → ℍ[ℝ])
      (w : ℝ → ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) (P : ℝ → Form M),
      ((∀ v, IsConnection (A v)) ∧ ∀ c, ContMDiff
        (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) × M => A p.1 c p.2) ∧
      ((∀ v, IsConnection (B v)) ∧ ∀ c, ContMDiff
        (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)) × M => B p.1 c p.2) ∧
      (∀ v, ∃ ν : Fin N → Form M,
        (∀ k : Fin N, IsGradient e
          ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) (A v) (ν k)) ∧
        ∀ z ∈ C.below (2 * N + 4), ∀ c, starCurvature e (A v) c z +
          ∑ k, (C.bandSign e (T k) * v.2.2.2 k) • ν k c z = 0) ∧
      (∀ v, ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ c, starCurvature e (B v) c z = 0) ∧
      (∀ v h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, A v c z = 0 ∧ B v c z = 0) ∧
      (IsOpen O ∧ ContMDiffOn (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)).prod (𝓡 3))
        𝓘(ℝ, ℍ[ℝ]) ∞ f (O ×ˢ univ) ∧ ∀ p ∈ O ×ˢ (univ : Set M), ‖f p‖ = 1) ∧
      (Continuous w ∧ ∀ t, w t ∈ O) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (w t).1 = t ∧ (w t).2.2.2 = u t ∧
        (∀ i, ‖(w t).2.1 i‖ < 1) ∧ (∀ i, ‖(w t).2.2.1 i‖ < 1) ∧
        f (w t, C.collar (C.base, 2 * N + 2)) = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (∀ τ : PathTransport C.U (unitary ℍ[ℝ]),
          IsFlatTransport e (A (w t)) Subtype.val τ → C.leftTuple τ = x t) ∧
        ∀ τ : PathTransport C.V (unitary ℍ[ℝ]),
          IsFlatTransport e (B (w t)) Subtype.val τ → C.rightTuple τ = y t) ∧
      (∃ a a' : Fin g → ℝ → ℍ[ℝ], (∀ i, ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (a' i)) ∧
        (∀ i t, ‖a i t‖ = 1 ∧ ‖a' i t‖ = 1) ∧ ∀ v,
          (∀ τ : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e (A v) Subtype.val τ →
            ∀ i, (C.leftTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
              Quaternion.toMatrix (a i v.1 * NormedSpace.exp (v.2.1 i).im)) ∧
          ∀ τ : PathTransport C.V (unitary ℍ[ℝ]), IsFlatTransport e (B v) Subtype.val τ →
            ∀ i, (C.rightTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
              Quaternion.toMatrix (a' i v.1 * NormedSpace.exp (v.2.2.1 i).im)) ∧
      (∀ t, IsConnection (P t)) ∧ (∀ c, Continuous fun q : ℝ × M => P q.1 c q.2) ∧
      (∀ c i, Continuous fun q : ℝ × M => e.deriv i (P q.1 c) q.2) ∧ P 1 = 0 ∧
      (∀ t, ∀ z ∈ C.below (2 * N + 5 / 2), ∀ c, P t c z = A (w t) c z) ∧
      (∀ t, ∀ z ∈ C.above (2 * N + 3 / 2), ∀ c,
        P t c z = gaugeTransform e (fun z' => f (w t, z')) (B (w t)) c z) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        C.IsLayerCritical e T (fun k => C.bandSign e (T k) * u t k) (P t) := by
  classical
  have hH : 0 ≤ 2 * (N : ℝ) := by positivity
  set H := 2 * (N : ℝ)
  obtain ⟨A, B, w₀, hA, hB, hAeq, -, hBf, hline, hw₀, hw₀I, hA1, hB1, hval, htup⟩ :=
    C.exists_realiseSides e hlineU hlineV T (b := H + 4) (by linarith) (by simp only [H]; linarith)
      hx hy hx1 hy1 hu hu1
  let W := ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin N → ℝ)
  have hc : ∀ l r : ℝ, IsClosed (C.heights (Icc l r)) := fun l r =>
    ((isCompact_univ.prod isCompact_Icc).image C.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hm : ∀ {J J' : Set ℝ}, J ⊆ J' → C.heights J ⊆ C.heights J' := fun h =>
    image_mono (prod_mono subset_rfl h)
  obtain ⟨O, f, hO, hwO, hf, hfn, hf1, hfK⟩ := exists_taperedGauge e
    (C.isOpen_heights isOpen_Ioo) (C.isConnected_heights (isConnected_Ioo (by linarith :
      H < H + 4))).isPreconnected
    ((isCompact_univ.prod isCompact_Icc).image C.isLocalDiffeomorph.contMDiff.continuous :
      IsCompact (C.heights (Icc (H + 1) (H + 3))))
    (hm fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (C.collar_mem_heights.2 ⟨by linarith, by linarith⟩ :
      C.collar (C.base, H + 2) ∈ C.heights (Ioo H (H + 4)))
    (hc (H + 5 / 4) (H + 11 / 4)) (C.isOpen_heights (isOpen_Ioo (a := H + 5 / 4) (b := H + 11 / 4)))
    (hm Ioo_subset_Icc_self) (C.isOpen_heights (isOpen_Ioo (a := H + 1) (b := H + 3)))
    (hm fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) (hm Ioo_subset_Icc_self)
    (hc (H + 3 / 2) (H + 5 / 2)) (hm fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    hA.2 hA.1 hB.2 hB.1 hw₀ (ContinuousLinearMap.fst ℝ ℝ _) (fun t ht => (hw₀I t ht).1) hA1 hB1
    (fun t ht => by
      obtain ⟨ν, hν, heq⟩ := hAeq (w₀ t)
      obtain ⟨-, hut, -⟩ := hw₀I t ht
      exact C.exists_slabGauge e T (u t) (hA.1 _) (hB.1 _) le_rfl hν
        (fun z hz a => by simpa [hut] using heq z hz a) (hBf _) (hline _)
        (htup t ht).1 (htup t ht).2 (hmeet t ht))
  set c : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hcI : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hc' : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  set w : ℝ → W := fun t => w₀ (c t)
  have hwI : ∀ t ∈ Icc (0 : ℝ) 1, w t = w₀ t := fun t ht => congrArg w₀ (hc' t ht)
  set B' : W → Form M := fun v => gaugeTransform e (fun z => f (v, z)) (B v)
  set P : ℝ → Form M := fun t a z =>
    if z ∈ C.below (H + 2) then A (w t) a z else B' (w t) a z
  -- on the overlap the two agree
  have hover : ∀ t p r, r ∈ Ioo (H + 3 / 2) (H + 5 / 2) → ∀ a,
      A (w t) a (C.collar (p, r)) = B' (w t) a (C.collar (p, r)) := fun t p r hr a =>
    (hfK (c t) (hcI t) _ (interior_maximal (hm Ioo_subset_Icc_self)
      (C.isOpen_heights isOpen_Ioo) (C.collar_mem_heights.2 hr))).2 a
  have hPA : ∀ t, ∀ z ∈ C.below (H + 5 / 2), ∀ a, P t a z = A (w t) a z := fun t z hz a => by
    by_cases h : z ∈ C.below (H + 2)
    · exact if_pos h
    rcases hz with hz | ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩
    · exact absurd (Or.inl hz) h
    rw [C.collar_mem_below (by linarith), not_lt] at h
    exact (if_neg (by rw [C.collar_mem_below (by linarith)]; linarith)).trans
      (hover t p r ⟨by linarith, hr⟩ a).symm
  have hPB : ∀ t, ∀ z ∈ C.above (H + 3 / 2), ∀ a, P t a z = B' (w t) a z := fun t z hz a => by
    by_cases h : z ∈ C.below (H + 2)
    · rcases h with h | ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩
      · exact absurd (Or.inl h) hz
      have hr' : r < H + 2 := hr
      exact (if_pos ((C.collar_mem_below (by linarith)).2 hr')).trans
        (hover t p r ⟨(C.collar_mem_above (by linarith)).1 hz, by linarith⟩ a)
    · exact if_neg h
  have hcover : ∀ z, z ∈ C.below (H + 5 / 2) ∨ z ∈ C.above (H + 3 / 2) := fun z => by
    by_cases h : z ∈ C.above (H + 3 / 2)
    · exact Or.inr h
    · exact Or.inl ((not_not.1 h).imp id fun h' =>
        hm (J' := Iio (H + 5 / 2)) (fun r hr => show r < H + 5 / 2 by linarith [hr.2]) h')
  have hB' : ∀ v ∈ O, IsConnection (B' v) := fun v hv =>
    isConnection_gaugeTransform e (mem_gaugeGroup_slice hO hf hfn hv) (hB.1 v)
  have hPc : ∀ t, IsConnection (P t) := fun t a => ⟨fun z => by
    rcases hcover z with hz | hz
    · exact ((hA.1 (w t) a).1 z).congr_of_eventuallyEq
        (eventually_of_mem ((C.isOpen_below (by linarith)).mem_nhds hz) fun y hy => hPA t y hy a)
    · exact ((hB' _ (hwO _ (hcI t)) a).1 z).congr_of_eventuallyEq
        (eventually_of_mem ((C.isOpen_above _).mem_nhds hz) fun y hy => hPB t y hy a), fun z => by
    rcases hcover z with hz | hz
    · rw [hPA t z hz a]; exact (hA.1 _ a).2 z
    · rw [hPB t z hz a]; exact (hB' _ (hwO _ (hcI t)) a).2 z⟩
  have hwc : Continuous w := hw₀.comp hcc
  have hone : (fun z => f (w 1, z)) = fun _ => 1 := funext fun z => by
    rw [hwI 1 (right_mem_Icc.2 zero_le_one)]
    exact hf1 z
  refine ⟨A, B, O, f, w, P, hA, hB, hAeq, hBf, hline, ⟨hO, hf, hfn⟩,
    ⟨hwc, fun t => hwO _ (hcI t)⟩, fun t ht => ?_, fun t ht => hwI t ht ▸ htup t ht, hval, hPc,
    fun a => ?_, fun a i => ?_, ?_, hPA, hPB, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hw₀I t ht
    rw [hwI t ht]
    obtain ⟨ν, hν, heq⟩ := hAeq (w₀ t)
    obtain ⟨h, hh, h0⟩ := C.exists_slabGauge e T (u t) (hA.1 _) (hB.1 _) le_rfl hν
      (fun z hz a => by simpa [h2] using heq z hz a) (hBf _) (hline _)
      (htup t ht).1 (htup t ht).2 (hmeet t ht)
    exact ⟨h1, h2, h3, h4, ((hfK t ht _ (interior_maximal (hm Ioo_subset_Icc_self)
      (C.isOpen_heights isOpen_Ioo) (C.collar_mem_heights.2
        ⟨by linarith, by linarith⟩))).1 h hh h0).trans h0⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    have hwz : Continuous fun q : ℝ × M => (w q.1, q.2) :=
      (hwc.comp continuous_fst).prodMk continuous_snd
    rcases hcover z with hz | hz
    · refine ((hA.2 a).continuous.comp hwz).continuousAt.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (t, z))
        ((C.isOpen_below (by linarith)).mem_nhds hz)] with q hq
      exact (hPA q.1 q.2 hq a).symm
    · refine (((contMDiffOn_gaugeTransform_family e hO hf hfn hB.2 a).continuousOn.comp_continuous
        hwz fun q => ⟨hwO _ (hcI q.1), trivial⟩).continuousAt.congr ?_)
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (t, z))
        ((C.isOpen_above _).mem_nhds hz)] with q hq
      exact (hPB q.1 q.2 hq a).symm
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    have hwz : Continuous fun q : ℝ × M => (w q.1, q.2) :=
      (hwc.comp continuous_fst).prodMk continuous_snd
    rcases hcover z with hz | hz
    · refine ((SeibergWitten.contMDiff_frameDeriv_family e.isFrame i (F := fun v y => A v a y)
        (hA.2 a)).continuous.comp hwz).continuousAt.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (t, z))
        ((C.isOpen_below (by linarith)).mem_nhds hz)] with q hq
      exact deriv_congr_germ e i (eventually_of_mem ((C.isOpen_below (by linarith)).mem_nhds hq)
        fun y hy => (hPA q.1 y hy a).symm)
    · have hV : IsOpen (O ×ˢ (univ : Set M)) := hO.prod isOpen_univ
      obtain ⟨G, hG, hGB⟩ := Gauge.exists_contMDiff_eventuallyEq hV
        (fun q hq => (contMDiffOn_gaugeTransform_family e hO hf hfn hB.2 a).contMDiffAt
          (hV.mem_nhds hq)) (x := (w t, z)) ⟨hwO _ (hcI t), trivial⟩
      refine ((SeibergWitten.contMDiff_frameDeriv_family e.isFrame i (F := fun v y => G (v, y))
        hG).continuous.comp hwz).continuousAt.congr ?_
      filter_upwards [hwz.continuousAt.eventually hGB.eventuallyEq_nhds,
        continuousAt_snd.preimage_mem_nhds (x := (t, z))
          ((C.isOpen_above _).mem_nhds hz)] with q hq hq'
      refine deriv_congr_germ e i ?_
      filter_upwards [(C.isOpen_above _).mem_nhds hq',
        hq.comp_tendsto ((Continuous.prodMk continuous_const continuous_id).tendsto' q.2
          (w q.1, q.2) rfl)] with y hy hy'
      exact hy'.trans (hPB q.1 y hy a).symm
  · funext a z
    rcases hcover z with hz | hz
    · rw [hPA 1 z hz a, hwI 1 (right_mem_Icc.2 zero_le_one), hA1]
    · rw [hPB 1 z hz a]
      show gaugeTransform e (fun z' => f (w 1, z')) (B (w 1)) a z = 0
      rw [hone, hwI 1 (right_mem_Icc.2 zero_le_one), hB1]
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  · obtain ⟨ν, hν, heq⟩ := hAeq (w t)
    have hut : (w t).2.2.2 = u t := by rw [hwI t ht]; exact (hw₀I t ht).2.1
    refine C.isLayerCritical_of_eqOn e T _ (h := H + 3 / 2) (h' := H + 5 / 2) (by linarith)
      (by simp only [H]; linarith) (by linarith) (hA.1 (w t)) (hPc t) hν (fun z hz a => ?_)
      (hPA t) fun z hz a => ?_
    · have hz' : z ∈ C.below (H + 4) := hz.imp id fun h' =>
          hm (J' := Iio (H + 4)) (fun r (hr : r < H + 5 / 2) => show r < H + 4 by linarith) h'
      simpa [hut] using heq z hz' a
    · rw [starCurvature_congr_germ e (fun a' => eventually_of_mem
        ((C.isOpen_above _).mem_nhds hz) fun y hy => hPB t y hy a') a,
        starCurvature_gaugeTransform e
          (mem_gaugeGroup_slice hO hf hfn (hwO _ (hcI t))) (hB.1 _),
        hBf _ z (Or.inr (C.above_subset_right _ hz)) a, mul_zero, zero_mul]

end FarTopology.InstantonClosed.Casson.CollarLayers
