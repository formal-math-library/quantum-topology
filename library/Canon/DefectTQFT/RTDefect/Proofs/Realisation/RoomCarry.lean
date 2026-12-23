/-
A map that carries walls, checked on rooms and on the rest.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Realisation.FrontPropagation
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Carried walls, room by room

A map of walls that respects their points and colours carries them as soon as it respects the
front sides in one room and outside the two rooms, when in both rooms the walls are products with
the depth: in the second room the agreement continues inwards from its inner rim to its outer
one.

## Main results

* `FieldTheoryResults.RTDefect.eventually_mem_front_collar_end`: agreement reaches the outer rim.
* `FieldTheoryResults.RTDefect.isCarried_of_rooms`: the walls are carried.
-/

open Set Filter Topology Function Manifold CategoryTheory MonoidalCategory
open DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Type*} [TopologicalSpace A]
  [TopologicalSpace B] {n : ℕ} [NeZero n]
  {W : WallPattern θ X} {W' : WallPattern θ Y} {U : Set X} {U' : Set Y} {K : X → Y}

/-- **Agreement reaches the outer rim of a room.**  Where the walls are products with the depth
in a collar, front sides that correspond near the points of positive depth over a point
correspond near the point of depth zero, if that goes to a tame point. -/
theorem eventually_mem_front_collar_end (hW' : W'.IsTameOn n U') (hK : Continuous K)
    (hsupp : ∀ y, K y ∈ W'.support ↔ y ∈ W.support)
    (hoff : ∀ y ∈ W.support, y ∉ W.front) (hoff' : ∀ y ∈ W'.support, y ∉ W'.front)
    {c : EuclideanHalfSpace 1 × B → X} (hc : IsOpenEmbedding c) {Sb Fb : Set B}
    (hcs : ∀ q, halfLineCoord q.1 ≤ 1 → (c q ∈ W.support ↔ q.2 ∈ Sb))
    (hcf : ∀ q, halfLineCoord q.1 ≤ 1 → (c q ∈ W.front ↔ q.2 ∈ Fb)) {b : B}
    (hb : b ∈ Sb) (hU : K (c (halfLineMk 0, b)) ∈ U')
    (hin : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᶠ y in 𝓝 (c (halfLineMk t, b)), K y ∈ W'.front ↔ y ∈ W.front) :
    ∀ᶠ y in 𝓝 (c (halfLineMk 0, b)), K y ∈ W'.front ↔ y ∈ W.front := by
  have h0 : halfLineCoord (halfLineMk (0 : ℝ)) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hs : c (halfLineMk 0, b) ∈ W.support := (hcs (_, _) (by rw [h0]; exact zero_le_one)).2 hb
  obtain ⟨ψ, hxψ, hψ⟩ := hW'.exists_chart _ ⟨(hsupp _).2 hs, hU⟩
  have hPo : IsOpen ((K ∘ c) ⁻¹' ψ.source) := ψ.open_source.preimage (hK.comp hc.continuous)
  have hpre : (fun p : ℝ × B => ((halfLineMk p.1, p.2) : EuclideanHalfSpace 1 × B)) ⁻¹'
      ((K ∘ c) ⁻¹' ψ.source) ∈ 𝓝 ((0 : ℝ), b) :=
    (hPo.preimage ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)).mem_nhds hxψ
  obtain ⟨T, hT, N, hN, hTN⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hT
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  have hP : ∀ t, 0 ≤ t → t < ε' → ∀ b' ∈ N, K (c (halfLineMk t, b')) ∈ ψ.source :=
    fun t ht ht' b' hb' => hTN (mk_mem_prod (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht]
      exact lt_of_lt_of_le ht' (min_le_left _ _))) hb')
  have hδ : 0 < ε' / 2 ∧ ε' / 2 < ε' ∧ ε' / 2 ≤ 1 :=
    ⟨half_pos hε', half_lt_self hε', by linarith [min_le_right ε 1]⟩
  have hNδ : ∀ᶠ b' in 𝓝 b, K (c (halfLineMk (ε' / 2), b')) ∈ W'.front ↔
      c (halfLineMk (ε' / 2), b') ∈ W.front :=
    ((hc.continuous.comp (Continuous.prodMk_right _)).tendsto b).eventually
      (hin _ hδ.1 hδ.2.2)
  have hnhd : c '' {q | halfLineCoord q.1 < ε' ∧
      (K (c (halfLineMk (ε' / 2), q.2)) ∈ W'.front ↔ c (halfLineMk (ε' / 2), q.2) ∈ W.front) ∧
        q.2 ∈ N} ∈ 𝓝 (c (halfLineMk 0, b)) := by
    rw [← hc.map_nhds_eq]
    refine image_mem_map ?_
    filter_upwards [(continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_const (show halfLineCoord ((halfLineMk 0, b) : EuclideanHalfSpace 1 × B).1 < ε'
        by rw [h0]; exact hε'),
      (continuous_snd.tendsto ((halfLineMk 0, b) : EuclideanHalfSpace 1 × B)).eventually hNδ,
      (continuous_snd.tendsto ((halfLineMk 0, b) : EuclideanHalfSpace 1 × B)).eventually hN]
      with q h1 h2 h3 using ⟨h1, h2, h3⟩
  filter_upwards [hnhd] with y hy
  obtain ⟨q, ⟨hqε, hqδ, hqN⟩, rfl⟩ := hy
  by_cases hq : c q ∈ W.support
  · exact iff_of_false (hoff' _ ((hsupp _).2 hq)) (hoff _ hq)
  have hε1 : ε' ≤ 1 := min_le_right _ _
  have hqS : q.2 ∉ Sb := fun h => hq ((hcs q (hqε.le.trans hε1)).2 h)
  let f : ℝ → ℝ := fun t => ψ (K (c (halfLineMk t, q.2))) 0
  have hfc : ContinuousOn f (Ico 0 ε') :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn (ψ.continuousOn.comp
      (hK.comp (hc.continuous.comp (continuous_halfLineMk.prodMk continuous_const))).continuousOn
        fun t ht => hP t ht.1 ht.2 _ hqN)
  have hne : ∀ t ∈ Ico (0 : ℝ) ε', f t ≠ 0 := fun t ht h =>
    hqS ((hcs (halfLineMk t, q.2) (by
      show halfLineCoord (halfLineMk t) ≤ 1
      rw [halfLineCoord_mk_of_nonneg ht.1]
      exact ht.2.le.trans hε1)).1
        ((hsupp _).1 ((hψ _ (hP t ht.1 ht.2 _ hqN)).1.2 h)))
  have hfront : ∀ t ∈ Ico (0 : ℝ) ε', K (c (halfLineMk t, q.2)) ∈ W'.front ↔ 0 < f t :=
    fun t ht => ⟨fun hm => (hne t ht).lt_or_gt.resolve_left fun hlt =>
      (hψ _ (hP t ht.1 ht.2 _ hqN)).2.2 hlt hm, (hψ _ (hP t ht.1 ht.2 _ hqN)).2.1⟩
  have hsign : ∀ t ∈ Ico (0 : ℝ) ε', ∀ s ∈ Ico (0 : ℝ) ε', 0 < f t → 0 < f s := by
    intro t ht s hs htp
    by_contra hsp
    obtain ⟨r, hr, hr0⟩ := isPreconnected_Ico.intermediate_value hs ht hfc
      (show (0 : ℝ) ∈ Icc (f s) (f t) from ⟨not_lt.1 hsp, htp.le⟩)
    exact hne r hr hr0
  have hqc : halfLineCoord q.1 ∈ Ico (0 : ℝ) ε' := ⟨halfLineCoord_nonneg _, hqε⟩
  have hqe : (halfLineMk (halfLineCoord q.1), q.2) = q :=
    Prod.ext (halfLine_ext (halfLineCoord_mk_of_nonneg hqc.1)) rfl
  have hδm : ε' / 2 ∈ Ico (0 : ℝ) ε' := ⟨hδ.1.le, hδ.2.1⟩
  rw [← hqe, hfront _ hqc, hqe, hcf q (hqε.le.trans hε1)]
  rw [hfront _ hδm, hcf (halfLineMk (ε' / 2), q.2)
    (by show halfLineCoord _ ≤ 1; rw [halfLineCoord_mk_of_nonneg hδ.1.le]; exact hδ.2.2)] at hqδ
  exact (Iff.intro (hsign _ hqc _ hδm) (hsign _ hδm _ hqc)).trans hqδ

/-- **Walls carried, room by room.** -/
theorem isCarried_of_rooms (hW : W.IsTameOn n U) (hW' : W'.IsTameOn n U') (hK : Continuous K)
    (hsupp : ∀ y, K y ∈ W'.support ↔ y ∈ W.support)
    (hcol : ∀ x : W.support, W'.colour ⟨K x, (hsupp x.1).2 x.2⟩ = W.colour x)
    (hoff : ∀ y ∈ W.support, y ∉ W.front) (hoff' : ∀ y ∈ W'.support, y ∉ W'.front)
    (hKU : MapsTo K U U')
    {o : EuclideanHalfSpace 1 × A → X} (ho : IsOpenEmbedding o) {Sa : Set A}
    (hos : ∀ q, halfLineCoord q.1 ≤ 1 → (o q ∈ W.support ↔ q.2 ∈ Sa))
    (hof : ∀ q, halfLineCoord q.1 ≤ 1 → (K (o q) ∈ W'.front ↔ o q ∈ W.front))
    (hoU : ∀ q, 0 < halfLineCoord q.1 → o q ∈ U)
    {c : EuclideanHalfSpace 1 × B → X} (hc : IsOpenEmbedding c) {Sb Fb : Set B}
    (hcs : ∀ q, halfLineCoord q.1 ≤ 1 → (c q ∈ W.support ↔ q.2 ∈ Sb))
    (hcf : ∀ q, halfLineCoord q.1 ≤ 1 → (c q ∈ W.front ↔ q.2 ∈ Fb))
    (hcU : ∀ q, 0 < halfLineCoord q.1 → c q ∈ U) (hcU' : ∀ b, K (c (halfLineMk 0, b)) ∈ U')
    {Mid : Set X}
    (hmid : ∀ x ∈ W.support, x ∈ Mid → ∀ᶠ y in 𝓝 x, K y ∈ W'.front ↔ y ∈ W.front)
    (hrim : ∀ b ∈ Sb, ∃ᶠ x in 𝓝 (c (halfLineMk 1, b)), x ∈ W.support ∧ x ∈ Mid)
    (hcover : ∀ x ∈ W.support, (∃ q, halfLineCoord q.1 ≤ 1 ∧ o q = x) ∨
      (∃ q, halfLineCoord q.1 ≤ 1 ∧ c q = x) ∨ x ∈ Mid) :
    W.IsCarried K W' := by
  refine ⟨hsupp, fun x hx => ?_, hcol⟩
  rcases hcover x hx with ⟨q, hq, rfl⟩ | ⟨⟨s, b⟩, hs, rfl⟩ | hm
  · have hlt : ∀ p : EuclideanHalfSpace 1 × A, halfLineCoord p.1 < 1 →
        ∀ᶠ y in 𝓝 (o p), K y ∈ W'.front ↔ y ∈ W.front := fun p hp => by
      rw [← ho.map_nhds_eq, eventually_map]
      filter_upwards [(continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt
        continuousAt_const hp] with r hr using hof r (le_of_lt hr)
    rcases hq.lt_or_eq with hq | hq
    · exact hlt q hq
    have hpos : 0 < halfLineCoord q.1 := hq ▸ one_pos
    refine eventually_mem_front_of_frequently hW hW' hK hsupp hoff hoff' ⟨hx, hoU q hpos⟩
      (hKU (hoU q hpos)) ?_
    have hlim : Tendsto (fun t : ℝ => o (halfLineMk t, q.2)) (𝓝[<] 1) (𝓝 (o q)) := by
      have h := ((ho.continuous.comp (continuous_halfLineMk.prodMk
        (continuous_const (y := q.2)))).tendsto
        (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      have he : q = (halfLineMk 1, q.2) :=
        Prod.ext (halfLine_ext (hq.trans (halfLineCoord_mk_of_nonneg zero_le_one).symm)) rfl
      rw [he]
      exact h
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t ht
    have htc : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht.1.le
    exact ⟨(hos (_, _) (htc.le.trans ht.2.le)).2 ((hos q hq.le).1 hx),
      hlt (_, _) (htc.trans_lt ht.2)⟩
  · have hb : b ∈ Sb := (hcs _ hs).1 hx
    have hmk : ∀ t : ℝ, 0 ≤ t → halfLineCoord (halfLineMk t) = t := fun _ ht =>
      halfLineCoord_mk_of_nonneg ht
    have hsup : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c (halfLineMk t, b) ∈ W.support := fun t h0 h1 =>
      (hcs (_, _) ((hmk t h0).le.trans h1)).2 hb
    have hUt : ∀ t : ℝ, 0 < t → c (halfLineMk t, b) ∈ U := fun t h0 =>
      hcU (_, _) (h0.trans_eq (hmk t h0.le).symm)
    have h1 : ∀ᶠ y in 𝓝 (c (halfLineMk 1, b)), K y ∈ W'.front ↔ y ∈ W.front :=
      eventually_mem_front_of_frequently hW hW' hK hsupp hoff hoff'
        ⟨hsup 1 zero_le_one le_rfl, hUt 1 one_pos⟩ (hKU (hUt 1 one_pos))
        ((hrim b hb).mono fun y hy => ⟨hy.1, hmid y hy.1 hy.2⟩)
    have hall : ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ᶠ y in 𝓝 (c (halfLineMk t, b)), K y ∈ W'.front ↔ y ∈ W.front := fun t ht ht1 => by
      have h := eventually_mem_front_of_segment hW hW' hK hsupp hoff hoff'
        (γ := fun r => c (halfLineMk (1 - r), b))
        (hc.continuous.comp ((continuous_halfLineMk.comp (continuous_const.sub continuous_id)).prodMk
          continuous_const)) (a := 0) (b := 1 - t)
        (fun r hr => ⟨⟨hsup _ (by linarith [hr.2]) (by linarith [hr.1]),
          hUt _ (by linarith [hr.2])⟩, hKU (hUt _ (by linarith [hr.2]))⟩)
        (by simpa using h1) (1 - t) ⟨by linarith, le_rfl⟩
      simpa using h
    have hse : halfLineMk (halfLineCoord s) = s :=
      halfLine_ext (hmk _ (halfLineCoord_nonneg s))
    rw [← hse]
    rcases (halfLineCoord_nonneg s).lt_or_eq with h | h
    · exact hall _ h hs
    · rw [← h]
      exact eventually_mem_front_collar_end hW' hK hsupp hoff hoff' hc hcs hcf hb (hcU' b) hall
  · exact hmid x hx hm

end FieldTheoryResults.RTDefect

end
