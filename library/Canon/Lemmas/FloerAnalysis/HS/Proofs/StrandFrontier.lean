/-
The regions of two families reach out of disjoint triangular regions, crossed by a strand or not.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandTriangle
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit

/-!
# Regions reaching the frontier of a triangle

Off the circles of two families let every point of a triangular region be joined, still off them,
to a point that is not interior to the region.  Then, for disjoint such regions, every region of
the two families reaches outside all of them.  This holds of a region whose inside the two
families miss.  It also holds of a region between the core of a band and two graphs that a strand
of the core crosses, for the core with either graph: next to the strand the region reaches the
side on the other graph.

## Main results

* `FloerAnalysis.HS.ReachesFrontier`: the property.
* `FloerAnalysis.HS.meetsEveryRegion_of_reachesFrontier`: disjoint regions with it.
* `FloerAnalysis.HS.reachesFrontier_of_region`: regions whose inside the families miss.
* `FloerAnalysis.Isotopy.IsBand.reachesFrontier_core_upper`,
  `FloerAnalysis.Isotopy.IsBand.reachesFrontier_core_lower`: strand regions.
-/

noncomputable section

open Set Filter Topology Metric Function Complex HeegaardFloer
open scoped Manifold ContDiff Real

namespace FloerAnalysis

namespace HS

variable {S : Type} [TopologicalSpace S]

/-- Every point of `X` off `P` is joined off `P` to a point that is not interior to `X`. -/
def ReachesFrontier (P X : Set S) : Prop :=
  ∀ p ∈ X, p ∉ P → ∃ q ∈ connectedComponentIn Pᶜ p, q ∉ interior X

variable [ChartedSpace ℂ S]

/-- **Disjoint regions.**  Where each of disjoint closed sets reaches its frontier off the circles
of two families, points dense off all of them meet every region of the two families. -/
theorem meetsEveryRegion_of_reachesFrontier {d n : ℕ} {a b : Fin d → Set S}
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) {X : Fin n → Set S}
    (hX : ∀ k, IsClosed (X k)) (hdisj : Pairwise (Function.onFun Disjoint X)) {P : Set S}
    (hP : P = ⋃ k, a k ∪ b k) (hreach : ∀ k, ReachesFrontier P (X k)) {D₀ : Set S}
    (hD : (⋃ k, X k)ᶜ ⊆ closure D₀) : MeetsEveryRegion a b D₀ := by
  subst hP
  refine meetsEveryRegion_of_dense ha hb (isClosed_iUnion_of_finite hX) hD fun p hpL hp hU => ?_
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨k, hk⟩ := mem_iUnion.1 hpL
  obtain ⟨q, hq, hqi⟩ := hreach k p hk hp
  have hUo : IsOpen (connectedComponentIn (⋃ k, a k ∪ b k)ᶜ p) :=
    (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl.connectedComponentIn
  refine hqi (mem_interior.2 ⟨_, fun s hs => ?_, hUo, hq⟩)
  set R : Set S := ⋃ j ∈ ({k}ᶜ : Set (Fin n)), X j with hRdef
  have hR : IsClosed R := (Set.toFinite _).isClosed_biUnion fun j _ => hX j
  have hRk : Disjoint (X k) R :=
    disjoint_iUnion₂_right.2 fun j hj => hdisj fun e => hj e.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (hX k) hR (fun x hx => ?_) ?_).resolve_right (fun h => ?_) hs
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hU hx)
    by_cases hjk : j = k
    · exact Or.inl (hjk ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hjk, hj⟩)
  · rw [disjoint_iff_inter_eq_empty.1 hRk, inter_empty]
  · exact disjoint_left.1 hRk hk (h (mem_connectedComponentIn hp))

omit [ChartedSpace ℂ S] in
/-- A connected set through `p` off `P` joins it to each of its points. -/
theorem mem_component_of_path {P : Set S} {p q : S} {γ : ℝ → S} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (hoff : ∀ t ∈ uIcc a b, γ t ∉ P) (hp : γ a = p)
    (hq : γ b = q) : q ∈ connectedComponentIn Pᶜ p :=
  (isPreconnected_uIcc.image γ hγ).subset_connectedComponentIn ⟨a, left_mem_uIcc, hp⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hoff t ht) ⟨b, right_mem_uIcc, hq⟩

variable [RiemannSurface S]

/-- **A region whose inside the families miss** reaches its frontier off them, when they leave a
point of its circle free. -/
theorem reachesFrontier_of_region {K A B P : Set S} {Φ : S → ℂ} {Ψ : ℂ → S}
    (h : IsTriangleRegion K A B Φ Ψ) (hoff : ∀ z ∈ ball (0 : ℂ) 1, Ψ z ∉ P)
    (hedge : ∃ z : ℂ, ‖z‖ = 1 ∧ Ψ z ∉ P) : ReachesFrontier P K := by
  intro p hp hpP
  obtain ⟨z, hz, hzP⟩ := hedge
  have hnot : ∀ w : ℂ, ‖w‖ = 1 → Ψ w ∉ interior K := fun w hw =>
    h.notMem_interior (by rw [h.right_inv w (mem_closedBall_zero_iff.2 hw.le)]; exact hw)
  rcases (mem_closedBall_zero_iff.1 (h.mapsTo hp)).lt_or_eq with hlt | heq
  swap
  · exact ⟨p, mem_connectedComponentIn hpP, h.notMem_interior heq⟩
  refine ⟨Ψ z, mem_component_of_path (γ := fun t : ℝ => Ψ ((1 - t) • Φ p + t • z)) (a := 0)
    (b := 1) (h.inv_continuousOn.comp (by fun_prop) fun t ht => ?_) (fun t ht => ?_)
    (by simpa using h.left_inv p hp) (by simp), hnot z hz⟩
  · rw [uIcc_of_le zero_le_one] at ht
    exact convex_closedBall (0 : ℂ) 1 (h.mapsTo hp) (mem_closedBall_zero_iff.2 hz.le)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)
  · rw [uIcc_of_le zero_le_one] at ht
    rcases ht.2.lt_or_eq with h1 | rfl
    swap
    · simpa using hzP
    refine hoff _ (mem_ball_zero_iff.2 ?_)
    calc ‖(1 - t) • Φ p + t • z‖ ≤ ‖(1 - t) • Φ p‖ + ‖t • z‖ := norm_add_le _ _
      _ = (1 - t) * ‖Φ p‖ + t := by
        rw [norm_smul, norm_smul, hz, Real.norm_of_nonneg (sub_nonneg.2 h1.le),
          Real.norm_of_nonneg ht.1, mul_one]
      _ < 1 := by nlinarith

end HS

namespace Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {L m R : ℝ}
  {g h : ℝ → ℝ}

/-- A point of the strip over the interval above or below the region is off it. -/
theorem IsBand.notMem_strandRegion (hG : IsBand G) (hs : IsStrand L m R g h) {t y : ℝ}
    (ht : t ∈ Icc L R) (hy : |y| < 1) (hout : g t < y ∨ y < strandFloor m h t) :
    G (t, y) ∉ strandRegion G L m R g h := by
  rintro ⟨p, hp, e⟩
  obtain rfl := hG.eq_of_strandRegion hs hp.1 ht (hs.mem_strip hp) hy e
  rcases hout with h' | h'
  exacts [hp.2.2.not_gt h', hp.2.1.not_gt h']

/-- A point on one of the graphs over the interval, where the band does not return, is no
interior point of the region. -/
theorem IsBand.notMem_interior_strandRegion (hG : IsBand G) (hs : IsStrand L m R g h) {t y : ℝ}
    (ht : t ∈ Icc L R) (hy : |y| < 1) (e : y = g t ∨ y = strandFloor m h t) :
    G (t, y) ∉ interior (strandRegion G L m R g h) := by
  intro hint
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      G (t, y + s) ∈ strandRegion G L m R g h ∧ |y + s| < 1 := by
    have hc : ContinuousAt (fun s : ℝ => G (t, y + s)) 0 :=
      (hG.contMDiff.continuous.comp (by fun_prop)).continuousAt
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, G (t, y + s) ∈ strandRegion G L m R g h ∧ |y + s| < 1 := by
      refine Eventually.and ((hc.eventually_mem
        (by simpa using isOpen_interior.mem_nhds hint)).mono fun s hs => interior_subset hs) ?_
      exact (show Continuous fun s : ℝ => |y + s| by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hy))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun s hs => h (by simpa [Real.dist_eq] using hs)⟩
  rcases e with e | e
  · obtain ⟨h1, h2⟩ := hball (δ / 2) (by rw [abs_of_pos] <;> linarith)
    exact hG.notMem_strandRegion hs ht h2 (Or.inl (by linarith)) h1
  · obtain ⟨h1, h2⟩ := hball (-(δ / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith)
    exact hG.notMem_strandRegion hs ht h2 (Or.inr
        (add_lt_of_le_of_neg e.le (neg_lt_zero.2 (div_pos hδ zero_lt_two)))) h1

/-- A vertical segment in the band off `P` joins its ends. -/
theorem IsBand.mem_component_vertical (hG : IsBand G) {P : Set S} {t y y' : ℝ}
    (hoff : ∀ w ∈ uIcc y y', G (t, w) ∉ P) : G (t, y') ∈ connectedComponentIn Pᶜ (G (t, y)) :=
  HS.mem_component_of_path (γ := fun w => G (t, w))
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn hoff rfl rfl

/-- **The core and the upper graph.**  If `h` is positive right after `m` and the set where `g`
is positive has no gap from `m` on, the region reaches the graph of `h` off the core and the
graph of `g`. -/
theorem IsBand.reachesFrontier_core_upper (hG : IsBand G) (hs : IsStrand L m R g h) {P : Set S}
    (hP : ∀ p : ℝ × ℝ, p.1 ∈ Icc L R → |p.2| < 1 → G p ∈ P → p.2 = 0 ∨ p.2 = g p.1)
    (hev : ∀ᶠ t in 𝓝[>] m, 0 < h t)
    (hpos : ∀ t ∈ Icc m R, 0 < g t → ∀ s ∈ Icc m t, 0 < g s)
    (hcore : ∀ t, G (t, 0) ∈ P) (hupper : ∀ t ∈ Icc L R, G (t, g t) ∈ P) :
    HS.ReachesFrontier P (strandRegion G L m R g h) := by
  rintro _ ⟨⟨t, y⟩, hp, rfl⟩ hpP
  obtain ⟨ht, h1, h2⟩ := hp
  simp only at ht h1 h2 hpP
  have hy0 : y ≠ 0 := fun e => hpP (e ▸ hcore t)
  have hyg : y < g t := lt_of_le_of_ne h2 fun e => hpP (e ▸ hupper t ht)
  have hoff : ∀ s ∈ Icc L R, ∀ w : ℝ, |w| < 1 → w ≠ 0 → w ≠ g s → G (s, w) ∉ P :=
    fun s hs' w hw h0 hg hm => (hP (s, w) hs' hw hm).elim h0 hg
  rcases lt_or_gt_of_ne hy0 with hy | hy
  · -- below the core: down to the lower graph
    have htm : m < t := by
      by_contra hc
      rw [strandFloor, if_pos (not_lt.1 hc)] at h1
      exact h1.not_gt hy
    rw [strandFloor, if_neg htm.not_ge] at h1
    refine ⟨_, hG.mem_component_vertical fun w hw => ?_, hG.notMem_interior_strandRegion hs ht
      (hs.small t ht).2 (Or.inr (by rw [strandFloor, if_neg htm.not_ge]))⟩
    rw [uIcc_of_ge h1] at hw
    exact hoff t ht w (abs_lt.2 ⟨(abs_lt.1 (hs.small t ht).2).1.trans_le hw.1,
      hw.2.trans_lt (hy.trans_le zero_le_one)⟩) ((hw.2.trans_lt hy).ne) ((hw.2.trans_lt hyg).ne)
  -- above the core: towards the side after `m`
  obtain ⟨b, hb, hhpos⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  obtain ⟨t₁, ht₁, hh₁, hg₁⟩ : ∃ t₁, t₁ ∈ Ioo m R ∧ 0 < h t₁ ∧ ∀ s ∈ Icc (min t t₁) (max t t₁),
      0 < g s := by
    rcases le_or_gt t m with htm | htm
    · refine ⟨min b ((m + R) / 2), ⟨lt_min hb (left_lt_add_div_two.2 hs.lt_right),
        (min_le_right _ _).trans_lt (by linarith [hs.lt_right])⟩,
        hhpos ⟨lt_min hb (left_lt_add_div_two.2 hs.lt_right), min_le_left _ _⟩, fun s hs' => ?_⟩
      have hm1 : m < min b ((m + R) / 2) := lt_min hb (left_lt_add_div_two.2 hs.lt_right)
      rw [min_eq_left (htm.trans hm1.le), max_eq_right (htm.trans hm1.le)] at hs'
      rcases le_or_gt s m with hsm | hsm
      · rcases ht.1.lt_or_eq with hLt | rfl
        · exact hs.pos s ⟨hLt.trans_le hs'.1, hsm⟩
        · linarith [hs.zero_left]
      · have hsR : s < R := hs'.2.trans_lt ((min_le_right _ _).trans_lt
          (add_div_two_lt_right.2 hs.lt_right))
        exact (hhpos ⟨hsm, hs'.2.trans (min_le_left _ _)⟩).trans (hs.lt s ⟨hsm.le, hsR⟩)
    · have hm1 : m < min b ((m + t) / 2) := lt_min hb (left_lt_add_div_two.2 htm)
      have ht1 : min b ((m + t) / 2) < t := (min_le_right _ _).trans_lt (add_div_two_lt_right.2 htm)
      refine ⟨_, ⟨hm1, ht1.trans_le ht.2⟩, hhpos ⟨hm1, min_le_left _ _⟩, fun s hs' => ?_⟩
      rw [min_eq_right ht1.le, max_eq_left ht1.le] at hs'
      exact hpos t ⟨htm.le, ht.2⟩ (hy.trans hyg) s ⟨hm1.le.trans hs'.1, hs'.2⟩
  have hgt : 0 < g t := hy.trans hyg
  set c := y / g t with hc
  have hc0 : 0 < c := div_pos hy hgt
  have hc1 : c < 1 := (div_lt_one hgt).2 hyg
  have hI : ∀ s ∈ uIcc t t₁, s ∈ Icc L R := fun s hs' =>
    ⟨(le_min ht.1 (hs.lt_left.le.trans ht₁.1.le)).trans hs'.1,
      hs'.2.trans (max_le ht.2 ht₁.2.le)⟩
  have ht₁I : t₁ ∈ Icc L R := hI t₁ right_mem_uIcc
  have hg₁' : 0 < g t₁ := hg₁ t₁ ⟨min_le_right _ _, le_max_right _ _⟩
  have e1 : G (t₁, c * g t₁) ∈ connectedComponentIn Pᶜ (G (t, y)) := by
    refine HS.mem_component_of_path (γ := fun s => G (s, c * g s)) (a := t) (b := t₁)
      (hG.contMDiff.continuous.comp_continuousOn (continuousOn_id.prodMk
        (continuousOn_const.mul (hs.continuous_upper.mono hI)))) (fun s hs' => ?_) ?_ rfl
    · have hgs := hg₁ s hs'
      have hlt : c * g s < g s := mul_lt_of_lt_one_left hgs hc1
      refine hoff s (hI s hs') _ (abs_lt.2 ⟨by nlinarith, ?_⟩) (mul_pos hc0 hgs).ne' hlt.ne
      exact hlt.le.trans_lt (abs_lt.1 (hs.small s (hI s hs')).1).2
    · show G (t, c * g t) = _
      rw [hc, div_mul_cancel₀ _ hgt.ne']
  refine ⟨G (t₁, h t₁), ?_, hG.notMem_interior_strandRegion hs ht₁I (hs.small t₁ ht₁I).2
    (Or.inr (by rw [strandFloor, if_neg ht₁.1.not_ge]))⟩
  rw [connectedComponentIn_eq e1]
  refine hG.mem_component_vertical fun w hw => ?_
  have hlt := hs.lt t₁ ⟨ht₁.1.le, ht₁.2⟩
  have hlo : 0 < w := (lt_min (mul_pos hc0 hg₁') hh₁).trans_le hw.1
  have hhi : w < g t₁ := hw.2.trans_lt (max_lt (by nlinarith) hlt)
  exact hoff t₁ ht₁I w (abs_lt.2 ⟨by linarith,
    hhi.le.trans_lt (abs_lt.1 (hs.small t₁ ht₁I).1).2⟩) hlo.ne' hhi.ne

/-- **The core and the lower graph.**  If `h` stays negative up to `R` from any point after `m`
at which it is negative, the region reaches the graph of `g` off the core and the graph of
`h`. -/
theorem IsBand.reachesFrontier_core_lower (hG : IsBand G) (hs : IsStrand L m R g h) {P : Set S}
    (hP : ∀ p : ℝ × ℝ, p.1 ∈ Icc L R → |p.2| < 1 → G p ∈ P → p.2 = 0 ∨ p.2 = h p.1)
    (hneg : ∀ t ∈ Ioc m R, h t < 0 → ∀ s ∈ Icc t R, h s < 0)
    (hcore : ∀ t, G (t, 0) ∈ P) (hlower : ∀ t ∈ Icc L R, G (t, h t) ∈ P) :
    HS.ReachesFrontier P (strandRegion G L m R g h) := by
  rintro _ ⟨⟨t, y⟩, hp, rfl⟩ hpP
  obtain ⟨ht, h1, h2⟩ := hp
  simp only at ht h1 h2 hpP
  have hy0 : y ≠ 0 := fun e => hpP (e ▸ hcore t)
  have hoff : ∀ s ∈ Icc L R, ∀ w : ℝ, |w| < 1 → w ≠ 0 → w ≠ h s → G (s, w) ∉ P :=
    fun s hs' w hw h0 hg hm => (hP (s, w) hs' hw hm).elim h0 hg
  rcases lt_or_gt_of_ne hy0 with hy | hy
  swap
  · -- above the core: up to the upper graph
    have hyh : h t < y := by
      rcases lt_or_ge t m with htm | htm
      · exact (hs.neg t ⟨ht.1, htm⟩).trans hy
      · refine lt_of_le_of_ne ?_ fun e => hpP (e ▸ hlower t ht)
        rcases eq_or_lt_of_le htm with rfl | htm'
        · rw [hs.zero_middle]; exact hy.le
        · rwa [strandFloor, if_neg htm'.not_ge] at h1
    refine ⟨_, hG.mem_component_vertical fun w hw => ?_, hG.notMem_interior_strandRegion hs ht
      (hs.small t ht).1 (Or.inl rfl)⟩
    rw [uIcc_of_le h2] at hw
    exact hoff t ht w (abs_lt.2 ⟨by linarith [hw.1], by linarith [(abs_lt.1 (hs.small t ht).1).2,
      hw.2]⟩) ((hy.trans_le hw.1).ne') ((hyh.trans_le hw.1).ne')
  -- below the core: towards the right end
  have htm : m < t := by
    by_contra hc
    rw [strandFloor, if_pos (not_lt.1 hc)] at h1
    exact h1.not_gt hy
  rw [strandFloor, if_neg htm.not_ge] at h1
  have hyh : h t < y := lt_of_le_of_ne h1 fun e => hpP (e ▸ hlower t ht)
  have htR : t < R := lt_of_le_of_ne ht.2 fun e => by
    subst e
    exact h2.not_gt (hs.meet_right.trans_lt hyh)
  have hht : h t < 0 := hyh.trans hy
  have hhR : g R < 0 := hs.meet_right ▸ hneg t ⟨htm, ht.2⟩ hht R ⟨ht.2, le_rfl⟩
  obtain ⟨s₁, hgs₁, hs₁⟩ : ∃ s₁, g s₁ < 0 ∧ s₁ ∈ Ioo t R := by
    have hcont : ContinuousWithinAt g (Icc L R) R :=
      hs.continuous_upper R ⟨(ht.1.trans ht.2), le_rfl⟩
    have h' : ∀ᶠ s in 𝓝[<] R, g s < 0 := by
      refine (hcont.mono_of_mem_nhdsWithin ?_).eventually (gt_mem_nhds hhR)
      exact mem_of_superset (Ico_mem_nhdsLT (hs.lt_left.trans hs.lt_right)) Ico_subset_Icc_self
    exact (h'.and (Ioo_mem_nhdsLT htR)).exists
  set c := y / h t with hc
  have hc0 : 0 < c := div_pos_of_neg_of_neg hy hht
  have hc1 : c < 1 := (div_lt_one_of_neg hht).2 hyh
  have hI : ∀ s ∈ uIcc t s₁, s ∈ Icc L R := fun s hs' => by
    rw [uIcc_of_le hs₁.1.le] at hs'
    exact ⟨ht.1.trans hs'.1, hs'.2.trans hs₁.2.le⟩
  have hs₁I : s₁ ∈ Icc L R := hI s₁ right_mem_uIcc
  have hh₁ : h s₁ < 0 := hneg t ⟨htm, ht.2⟩ hht s₁ ⟨hs₁.1.le, hs₁.2.le⟩
  have e1 : G (s₁, c * h s₁) ∈ connectedComponentIn Pᶜ (G (t, y)) := by
    refine HS.mem_component_of_path (γ := fun s => G (s, c * h s)) (a := t) (b := s₁)
      (hG.contMDiff.continuous.comp_continuousOn (continuousOn_id.prodMk
        (continuousOn_const.mul (hs.continuous_lower.mono hI)))) (fun s hs' => ?_) ?_ rfl
    · rw [uIcc_of_le hs₁.1.le] at hs'
      have hhs := hneg t ⟨htm, ht.2⟩ hht s ⟨hs'.1, hs'.2.trans hs₁.2.le⟩
      have hlt : h s < c * h s := by nlinarith
      have hsI : s ∈ Icc L R := ⟨ht.1.trans hs'.1, hs'.2.trans hs₁.2.le⟩
      refine hoff s hsI _ (abs_lt.2 ⟨?_, by nlinarith⟩) (mul_neg_of_pos_of_neg hc0 hhs).ne hlt.ne'
      exact (abs_lt.1 (hs.small s hsI).2).1.trans_le hlt.le
    · show G (t, c * h t) = _
      rw [hc, div_mul_cancel₀ _ hht.ne]
  refine ⟨G (s₁, g s₁), ?_, hG.notMem_interior_strandRegion hs hs₁I (hs.small s₁ hs₁I).1
    (Or.inl rfl)⟩
  rw [connectedComponentIn_eq e1]
  refine hG.mem_component_vertical fun w hw => ?_
  have hlt : h s₁ < g s₁ := hs.lt s₁ ⟨(htm.trans hs₁.1).le, hs₁.2⟩
  have hlo : h s₁ < w := (lt_min (by nlinarith) hlt).trans_le hw.1
  have hhi : w < 0 := hw.2.trans_lt (max_lt (mul_neg_of_pos_of_neg hc0 hh₁) hgs₁)
  exact hoff s₁ hs₁I w (abs_lt.2 ⟨(abs_lt.1 (hs.small s₁ hs₁I).2).1.trans_le hlo.le,
    hhi.trans_le zero_le_one⟩) hhi.ne hlo.ne'

end Isotopy

end FloerAnalysis

end
