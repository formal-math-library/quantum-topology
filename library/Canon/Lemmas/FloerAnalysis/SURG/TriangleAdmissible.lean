/-
The quadruple of the surgery triangle is admissible.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandPiece
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FloerAnalysis.SURG.TriangleShortPaths
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperRegions

/-!
# Admissibility of the quadruple of the surgery triangle

A nowhere negative multi-periodic domain agrees at the far points with one of the coarse picture,
so it vanishes there when the coarse picture is admissible, and short paths across the lower
circles show that it does not jump along them.  So outside the inner bands and the inner cross it
is zero.  In a band two fibres meet the three graphs in opposite orders, which kills their
coefficients, and on the torus it is a domain of the model without a corner at the origin.
The same holds for a domain that may be negative in a small closed set that leaves two opposite
fibres of each band and the origin of the torus free.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.eq_zero_of_nonneg_off`: such domains vanish.
* `FloerAnalysis.Surgery.TriangleFrame.exists_admissible`: small widths give admissible quadruples
  in which weighted far points of the coarse picture have total zero.
-/

open Set Filter Topology Function Manifold Manifold3 FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

omit [RiemannSurface S] [Nonempty S] in
/-- The three upper families are those of `upperSet`. -/
theorem iUnion_upper (hε : 0 < ε) (hε' : ε ≤ 1) :
    (⋃ a ∈ {a : Fin 4 | a ≠ 0}, circleSet (F.families hε hε' a)) = F.upperSet hε hε' := by
  refine Subset.antisymm (iUnion₂_subset fun a ha => ?_) ?_
  · fin_cases a
    exacts [absurd rfl ha, subset_union_left.trans subset_union_left,
      subset_union_right.trans subset_union_left, subset_union_right]
  · rintro x ((hx | hx) | hx)
    exacts [mem_biUnion (show (1 : Fin 4) ≠ 0 by decide) hx,
      mem_biUnion (show (2 : Fin 4) ≠ 0 by decide) hx,
      mem_biUnion (show (3 : Fin 4) ≠ 0 by decide) hx]

variable [CompactSpace S] (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

omit [CompactSpace S] in
/-- **The coarse domain of a multi-periodic domain.** -/
theorem IsSmall.exists_coarseDomain (h : F.IsSmall Q K circ lo hi ch q hε hε') {φ : S → ℤ}
    (hφ : (F.quadruple h hS hc).IsMultiPeriodicDomain φ) :
    ∃ φ', IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ' ∧
      EqOn φ' φ Q := by
  refine exists_periodicDomain_eqOn (M := F.quadruple h hS hc) (φ := φ) 0 h.isFarData
    (fun i hi => ?_) (singleton_subset_iff.2 h.base_mem)
    (singleton_subset_iff.2 ⟨(0 : Fin 1), rfl⟩) hφ
  have hK := h.isFarData.disjoint
  rw [circleSet_coarseSystem] at hK
  fin_cases i
  exacts [absurd rfl hi, (hK.mono_right subset_union_left).symm, h.isThin.middle_disjoint.symm,
    h.isThin.longitude_disjoint.symm]

/-- **Domains without negative values off a small set vanish** when the coarse picture is
admissible and the thin families miss short paths across the lower circles: the set holds no far
point, in each band it misses two opposite fibres where the graphs are apart, and it misses a
square about the origin of the torus. -/
theorem IsSmall.eq_zero_of_nonneg_off (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε8 : ε < 1 / 8)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0)
    {G : CutFamily S (Fin (t + 1))} (hG : ∀ k, G.curve k = range (F.lower k)) {C : Set S}
    (hpaths : ∀ k, ∃ (x y : S) (γ : Path x y), range γ ⊆ C ∧
      crossing (G.isCut k) γ = 1 ∧ (∀ j, j ≠ k → crossing (G.isCut j) γ = 0) ∧
      ∀ e, e = x ∨ e = y → e ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) ∧
        ∀ D, Disjoint D C → ∃ u ∈ Q, u ∈ connectedComponentIn
          ((univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) \ D) e)
    (hC : Disjoint (F.upperSet hε hε') C) {O : Set S} (hOc : IsClosed O) (hOQ : Disjoint O Q)
    (hOband : ∀ i, ∃ θ, Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 ∧ Real.sin (θ - π / 3) ≠ 0 ∧
      ∀ y, |y| < 1 → F.band i (θ, y) ∉ O ∧ F.band i (θ + π, y) ∉ O)
    (hOtorus : ∀ x : ℝ × ℝ, |x.1| < 1 / 10 → |x.2| < 1 / 10 → F.squeezedTorus ε x ∉ O)
    {φ : S → ℤ} (hφ : (F.quadruple h hS hc).IsMultiPeriodicDomain φ)
    (hpos : ∀ x ∉ ⋃ a, circleSet (F.families hε hε' a), x ∉ O → 0 ≤ φ x) :
    ∀ x ∉ ⋃ a, circleSet (F.families hε hε' a), φ x = 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set M := F.quadruple h hS hc with hM
  have hr : ε ≤ F.radius := h.le_radius
  have hrpos := F.radius_pos
  -- the cuts and the lift
  have hfam : ∀ a, ∃ B : CutFamily S (Fin (t + 1)), ∀ c,
      B.curve c = range (F.families hε hε' a c) := fun a =>
    exists_cutFamily_of_circles (c := F.families hε hε' a) (M.curve_isSmoothEmbedding a)
      (M.curve_disjoint a)
  choose B hB using hfam
  set C' : Fin 4 → CutFamily S (Fin (t + 1)) := Function.update B 0 G with hC'
  have hcurve : ∀ a c, (C' a).curve c = range (F.families hε hε' a c) := fun a c => by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [hC', update_self]; exact hG c
    · rw [hC', update_of_ne ha]; exact hB a c
  have hu : ∀ a, (C' a).union = circleSet (F.families hε hε' a) := fun a => iUnion_congr (hcurve a)
  have hall : (⋃ a, (C' a).union) = ⋃ a, circleSet (F.families hε hε' a) := iUnion_congr hu
  have hother : ∀ a, otherCuts C' a = ⋃ b ∈ {b | b ≠ a}, circleSet (F.families hε hε' b) :=
    fun a => by simp only [otherCuts, hu]
  have hX : CrossesSeparately C' := by
    intro a a' hne x hx
    rw [hu, hu] at hx
    refine ⟨?_, fun b hb hb' hxb => ?_⟩
    · rw [hu, hother]
      exact M.exists_isCrossingChart a ⟨hx.1, mem_iUnion₂.2 ⟨a', hne.symm, hx.2⟩⟩
    · rw [hu] at hxb
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hx.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hx.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hxb
      exact (M.no_triple_point a a' b hne hb'.symm hb.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N, L, hL⟩ := exists_multiLift hX (b := range M.w) (φ := φ) fun a => by
    rw [hu, hother]
    exact hφ a
  have hwall : F.base ∉ ⋃ a, circleSet (F.families hε hε' a) := fun hm =>
    let ⟨a, ha⟩ := mem_iUnion.1 hm
    M.w_notMem (0 : Fin 1) a ha
  have hwz : φ F.base = 0 := (hφ 0).2.1 _ ⟨(0 : Fin 1), rfl⟩
  -- zero at the far points
  obtain ⟨φ', hφ', heq⟩ := h.exists_coarseDomain hS hc hφ
  set T := univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) with hT
  have hQoff : ∀ u ∈ Q, u ∉ ⋃ a, circleSet (F.families hε hε' a) := fun u hu hm => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    fin_cases a
    · exact (h.isFarData.off hu).2 (Or.inl ha)
    · exact (h.isFarData.off hu).2 (Or.inr (by rw [circleSet_coarseSystem]; exact Or.inl ha))
    · exact disjoint_left.1 h.isThin.middle_disjoint (h.isFarData.subset hu) ha
    · exact disjoint_left.1 h.isThin.longitude_disjoint (h.isFarData.subset hu) ha
  have hφ'T : ∀ v ∈ T, φ' v = 0 := hcoarse φ' hφ' fun v hv => by
    obtain ⟨u, hu, huQ⟩ := h.isFarData.meets v hv
    rw [← hφ'.1 v hv u hu, heq huQ]
    exact hpos u (hQoff u huQ) (disjoint_right.1 hOQ huQ)
  have hQzero : ∀ u ∈ Q, φ u = 0 := fun u hu => by
    rw [← heq hu]; exact hφ'T u (h.isFarData.off hu)
  -- no jump along the lower circles
  have hD : otherCuts C' 0 = F.upperSet hε hε' := by rw [hother]; exact iUnion_upper hε hε'
  have hN0 : ∀ k, N 0 k = 0 := by
    intro k
    have hG0 : C' 0 = G := update_self ..
    refine coeff_eq_zero_of_shortPaths hL 0 (Z := circleSet F.coarseSystem) (C := C) (fun e he => ?_)
      hQzero (hD ▸ hC) (by rw [hu, hG0]; exact hpaths k)
    rw [hu, hother] at he ⊢
    exact (hφ 0).1 e he
  -- a continuous extension is zero where the basepoint can be reached
  have hjoined : ∀ {D : Set S} {g : S → ℤ}, ContinuousOn g Dᶜ →
      (∀ x ∉ ⋃ a, (C' a).union, g x = φ x) → ∀ {x : S},
      F.base ∈ connectedComponentIn Dᶜ x → g x = 0 := by
    intro D g hg hgφ x hx
    have hxD : x ∈ Dᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hx⟩
    rw [isPreconnected_connectedComponentIn.constant (hg.mono (connectedComponentIn_subset _ _))
      (mem_connectedComponentIn hxD) hx, hgφ _ (hall ▸ hwall), hwz]
  obtain ⟨φ₁, hφ₁, hφ₁e⟩ := exists_continuousOn_lift hL (C := F.upperSet hε hε') fun a i hN => by
    rcases eq_or_ne a 0 with rfl | ha
    · exact absurd (hN0 i) hN
    rw [hcurve, ← iUnion_upper hε hε']
    exact (subset_iUnion (fun c => range (F.families hε hε' a c)) i).trans
      (subset_biUnion_of_mem (u := fun a => circleSet (F.families hε hε' a)) ha)
  -- the bands
  have hbands : IsBandSystem F.band := isBandSystem F.isBand F.band_disjoint
  have hlast : ∀ a, a ≠ 0 → range (F.families hε hε' a (Fin.last t)) ⊆
      F.torus '' cross F.radius := by
    intro a ha
    fin_cases a
    · exact absurd rfl ha
    · simp only [families, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, meridianSystem,
        Fin.snoc_last]
      rw [F.range_meridian]
      exact range_subset_iff.2 fun v => mem_image_of_mem _ (F.meridian_mem_cross v)
    · simp only [families, Fin.reduceFinMk, Matrix.cons_val, middleSystem, Fin.snoc_last]
      rw [F.range_longitude_graph fun u => ⟨-1, by
        have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
          (3 / 10) u 1
        push_cast at this ⊢
        linarith⟩]
      exact range_subset_iff.2 fun v => mem_image_of_mem _
        (diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hr v)
    · simp only [families, Fin.reduceFinMk, Matrix.cons_val, longitudeSystem, Fin.snoc_last]
      rw [F.range_longitude]
      exact range_subset_iff.2 fun v => mem_image_of_mem _ (F.longitude_mem_cross v)
  have hbandN : ∀ (i : Fin t) a, a ≠ 0 → N a i.castSucc = 0 := by
    intro i a ha
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ha
    let f : Fin 3 → ℝ → ℝ :=
      ![fun _ => 0, fun s => ε * Real.sin s, fun s => 2 * ε * Real.sin (s - π / 3)]
    have hb : ∀ c θ, |f c θ| < 1 / 2 := fun c θ => by
      fin_cases c
      · simp [f]
      · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one, abs_mul,
          abs_of_pos hε]
        nlinarith [Real.abs_sin_le_one θ]
      · simp only [f, Matrix.cons_val, Fin.reduceFinMk, abs_mul, abs_of_pos hε, abs_two]
        nlinarith [Real.abs_sin_le_one (θ - π / 3)]
    have hper : ∀ c, Periodic (f c) (2 * π) := fun c θ => by
      fin_cases c
      · rfl
      · simp [f, Real.sin_add_two_pi]
      · simp only [f, Matrix.cons_val, Fin.reduceFinMk]
        rw [show θ + 2 * π - π / 3 = θ - π / 3 + 2 * π by ring, Real.sin_add_two_pi]
    have hrange : ∀ c : Fin 3, range (F.families hε hε' c.succ i.castSucc) =
        range fun θ => F.band i (θ, f c θ) := fun c => by
      rw [← F.range_band_graph i (hper c)]
      fin_cases c <;>
        simp [families, f, meridianSystem, middleSystem, longitudeSystem, Pi.zero_def]
    have hz : ∀ e : ℝ, |e| = 1 / 2 →
        ∀ᶠ x in 𝓝 (F.band i (0, e)), x ∉ ⋃ a, (C' a).union → φ x = 0 := by
      intro e he
      have hn := F.band_notMem_inner i (p := (0, e)) he
      have hnu : F.band i (0, e) ∈ (F.upperSet hε hε')ᶜ :=
        fun hm => hn (F.upperSet_subset_inner hε hε8 hr hm)
      have h0 := hjoined hφ₁ hφ₁e
        (F.base_mem_component_of_notMem_inner hε8 hr subset_rfl hn)
      filter_upwards [eventually_eq_of_continuousOn
        (hD ▸ isClosed_otherCuts (F := C') 0).isOpen_compl hφ₁ hnu] with x hx hxo
      rw [← hφ₁e x hxo, hx, h0]
    obtain ⟨θ₀, hs₀, hc₀, hd₀, hfib⟩ := hOband i
    have hval : ∀ c : Fin 3, f c (θ₀ + π) = -f c θ₀ := fun c => by
      fin_cases c
      · simp [f]
      · simp [f, Real.sin_add_pi]
      · simp only [f, Matrix.cons_val, Fin.reduceFinMk]
        rw [show θ₀ + π - π / 3 = θ₀ - π / 3 + π by ring, Real.sin_add_pi]
        ring
    have h12 : 2 * ε * Real.sin (θ₀ - π / 3) - ε * Real.sin θ₀ =
        -(√3 * ε * Real.cos θ₀) := by
      rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have hsep : ε * Real.sin θ₀ ≠ 0 ∧ 2 * ε * Real.sin (θ₀ - π / 3) ≠ 0 ∧
        2 * ε * Real.sin (θ₀ - π / 3) ≠ ε * Real.sin θ₀ := by
      refine ⟨mul_ne_zero hε.ne' hs₀, mul_ne_zero (by positivity) hd₀, fun e => ?_⟩
      rw [e, sub_self, eq_comm, neg_eq_zero] at h12
      exact mul_ne_zero (mul_ne_zero (by positivity) hε.ne') hc₀ h12
    refine HS.coeff_eq_zero_of_band hbands hL (l := i) (s := fun c : Fin 3 => (c.succ, i.castSucc))
      (fun c c' e => Fin.succ_injective _ (congrArg Prod.fst e)) (f := f)
      (fun c => by fin_cases c <;> simp [f] <;> fun_prop) hper
      (fun c θ => ⟨by linarith [(abs_lt.1 (hb c θ)).1], by linarith [(abs_lt.1 (hb c θ)).2]⟩)
      (fun c => (hcurve _ _).trans (hrange c)) (fun a c hac => ?_)
      (lo := (0, -(1 / 2))) (hi := (0, 1 / 2)) ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩
      (fun c => by linarith [(abs_lt.1 (hb c 0)).1]) (fun c => by linarith [(abs_lt.1 (hb c 0)).2])
      (hz _ (by norm_num)) (hz _ (by norm_num)) (θ₀ := θ₀) (θ₁ := θ₀ + π)
      (fun c c' e => ?_) (fun c c' e => ?_) (fun θ hθ y hy _ => ?_) k
    · rcases eq_or_ne a 0 with rfl | ha0
      · exact Or.inl (hN0 c)
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 ha0
      refine Or.inr (disjoint_left.2 ?_)
      rw [hcurve]
      rintro _ hm ⟨p, ⟨-, hp⟩, rfl⟩
      have hp1 : |p.2| < 1 := abs_lt.2 hp
      induction c using Fin.lastCases with
      | last =>
        obtain ⟨v, hv, he⟩ := hlast k'.succ (Fin.succ_ne_zero k') hm
        exact F.band_ne_torus i p hp1 v hv he.symm
      | cast j =>
        have hr' : range (F.families hε hε' k'.succ j.castSucc) =
            range fun θ => F.band j (θ, f k' θ) := by
          rw [← F.range_band_graph j (hper k')]
          fin_cases k' <;>
            simp [families, f, meridianSystem, middleSystem, longitudeSystem, Pi.zero_def]
        rw [hr'] at hm
        obtain ⟨θ, hθ⟩ := hm
        obtain rfl := F.band_disjoint j i _ p (by linarith [hb k' θ]) hp1 hθ
        exact hac ⟨k', rfl⟩
    · fin_cases c <;> fin_cases c' <;> (try rfl) <;> exfalso <;>
        simp [f] at e <;> grind
    · rw [hval c, hval c']
      linarith
    · have hnO : F.band i (θ, y) ∉ O := by
        rcases hθ with rfl | rfl
        exacts [(hfib y (abs_lt.2 hy)).1, (hfib y (abs_lt.2 hy)).2]
      filter_upwards [hOc.isOpen_compl.mem_nhds hnO] with x hxO hx
      exact hpos x (hall ▸ hx) hxO
  -- the torus
  set T₃ : Set S := ⋃ a ∈ {a : Fin 4 | a ≠ 0}, range (F.families hε hε' a (Fin.last t)) with hT₃
  have hT₃u : T₃ ⊆ F.upperSet hε hε' := by
    rw [← iUnion_upper hε hε']
    exact biUnion_mono subset_rfl fun a _ =>
      subset_iUnion (fun c => range (F.families hε hε' a c)) (Fin.last t)
  obtain ⟨g, hg, hge⟩ := exists_continuousOn_lift hL (C := T₃) fun a i hN => by
    rcases eq_or_ne a 0 with rfl | ha
    · exact absurd (hN0 i) hN
    induction i using Fin.lastCases with
    | last => rw [hcurve]; exact subset_biUnion_of_mem (u := fun a =>
        range (F.families hε hε' a (Fin.last t))) ha
    | cast i => exact absurd (hbandN i a ha) hN
  have hgz : ∀ {x : S}, F.base ∈ connectedComponentIn T₃ᶜ x → g x = 0 := hjoined hg hge
  have hcr : ∀ {x : ℝ × ℝ}, x ∈ TorusModel.bands (1 / 8) → squeezePair ε x ∈ cross F.radius :=
    fun hx => squeezePair_mem_cross hε (by linarith) hx
  have hT₃m : ∀ {x : ℝ × ℝ}, squeezePair ε x ∈ cross F.radius →
      x ∉ TorusModel.curves (3 / 10) → F.squeezedTorus ε x ∉ T₃ := fun hx hxc hm =>
    hxc ((F.squeezedTorus_mem_upperSet_iff hε h.lt_half hr hx).1 (hT₃u hm))
  have hcont : ∀ {x : ℝ × ℝ}, squeezePair ε x ∈ cross F.radius →
      ContinuousAt (F.squeezedTorus ε) x := fun hx =>
    (F.squeezedTorus_pos hε hε' hx).1.contMDiffAt.continuousAt
  set G' : ℝ × ℝ → ℤ := fun x => g (F.squeezedTorus ε x) with hG'
  have hdom : TorusModel.IsDomain (1 / 8) (3 / 10) G' := by
    refine ⟨fun x m => ?_, fun x m => ?_, fun T' hT' hsub x hx y hy => ?_⟩
    · rw [hG', show (x.1 + m, x.2) = (x.1 + (m : ℝ), x.2 + ((0 : ℤ) : ℝ)) by simp]
      simp only [F.squeezedTorus_periodic]
    · rw [hG', show (x.1, x.2 + m) = (x.1 + ((0 : ℤ) : ℝ), x.2 + (m : ℝ)) by simp]
      simp only [F.squeezedTorus_periodic]
    · refine hT'.constant (f := G') (hg.comp (fun z hz => ?_) fun z hz => ?_) hx hy
      · exact (hcont (hcr (hsub hz).1)).continuousWithinAt
      · exact hT₃m (hcr (hsub hz).1) (hsub hz).2
  -- zero in the hexagon, next to a point outside the bands
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ TorusModel.hexagon (3 / 10) ∩ TorusModel.bands (1 / 8),
      G' z = 0 := by
    have hq : squeezePair ε (3 / 8, 1 / 2) ∈ cross F.radius := by
      refine mem_cross.2 (Or.inl ⟨0, ?_⟩)
      simp only [squeezePair]
      rw [squeeze_eq (by norm_num) (by norm_num) (m := 0) ⟨by norm_num, by norm_num⟩,
        middleStep_eq_zero (by norm_num) (by norm_num)]
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    have hqb : ((3 / 8, 1 / 2) : ℝ × ℝ) ∉ TorusModel.bands (1 / 8) := by
      rintro (⟨m, hm⟩ | ⟨m, hm⟩) <;> simp only at hm <;> rw [abs_lt] at hm <;>
        rcases le_or_gt m 0 with h' | h'
      all_goals first
        | (have : (m : ℝ) ≤ 0 := by exact_mod_cast h'); linarith
        | (have : (1 : ℝ) ≤ m := by exact_mod_cast h'); linarith
    have hq0 := hgz (F.base_mem_component_of_notMem_bands hε8 hr hT₃u hq hqb)
    have hqT : F.squeezedTorus ε (3 / 8, 1 / 2) ∈ T₃ᶜ :=
      hT₃m hq fun h' => hqb (mem_bands_of_mem_curves h')
    have hT₃c : IsClosed T₃ := (Set.toFinite _).isClosed_biUnion fun a _ =>
      (isCompact_range ((M.isCurveFamily_curve a).continuous (Fin.last t))).isClosed
    have hev : ∀ᶠ x : ℝ in 𝓝[<] (3 / 8), G' (x, 1 / 2) = 0 ∧ 1 / 4 < x ∧ x < 3 / 8 := by
      refine Filter.Eventually.and ?_ ((eventually_gt_nhds (by norm_num)).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)
      have hc : ContinuousAt (fun x : ℝ => F.squeezedTorus ε (x, 1 / 2)) (3 / 8) :=
        (hcont hq).comp (f := fun x : ℝ => (x, (1 / 2 : ℝ))) (by fun_prop)
      filter_upwards [(hc.eventually (eventually_eq_of_continuousOn hT₃c.isOpen_compl hg
        hqT)).filter_mono nhdsWithin_le_nhds] with x hx
      rw [hG']
      exact hx.trans hq0
    obtain ⟨x, hx0, hx1, hx2⟩ := hev.exists
    exact ⟨(x, 1 / 2), ⟨⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, by linarith,
      by linarith⟩, Or.inl ⟨0, by push_cast; rw [abs_lt]; constructor <;> linarith⟩⟩, hx0⟩
  -- the lower circles avoid the origin, where there is no corner
  have hlow : ∀ x : ℝ × ℝ, |x.1| < 3 / 8 → |x.2| < 3 / 8 →
      squeezePair ε x ∈ cross F.radius ∧ F.squeezedTorus ε x ∉ circleSet F.lower := by
    intro x h1 h2
    have hsq : ∀ a : ℝ, |a| < 3 / 8 → |squeeze (1 / 8) ε a| < F.radius := fun a ha => by
      rw [squeeze_eighth_of_abs_lt (m := 0) (by simpa using ha)]
      push_cast
      rw [zero_add, sub_zero, abs_mul, abs_of_pos hε]
      nlinarith [abs_nonneg a]
    refine ⟨mem_cross.2 (Or.inl ⟨0, by simpa [squeezePair] using hsq _ h1⟩),
      F.lower_avoids _ (hsq _ h1).le (hsq _ h2).le⟩
  have hsign : ∀ x : ℝ × ℝ, |x.1| < 1 / 10 → |x.2| < 1 / 10 →
      (F.squeezedTorus ε x ∈ circleSet F.meridianSystem ↔ x.1 = 0) ∧
      (F.squeezedTorus ε x ∈ otherCuts C' 1 ↔ x.2 = 0) := by
    intro x h1 h2
    obtain ⟨hx, hxl⟩ := hlow x (by linarith) (by linarith)
    have hint : ∀ {a : ℝ} {m : ℤ}, |a| < 1 → a = m → a = 0 := fun {a m} ha hm => by
      rw [hm, ← Int.cast_abs] at ha
      have : |m| < 1 := by exact_mod_cast ha
      rw [Int.abs_lt_one_iff] at this
      rw [hm, this, Int.cast_zero]
    refine ⟨⟨fun hm => ?_, fun h0 => ?_⟩, ⟨fun hm => ?_, fun h0 => ?_⟩⟩
    · obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_meridianSystem_iff hε hε' hx).1 hm
      exact hint (by linarith) hm
    · exact (F.squeezedTorus_mem_meridianSystem_iff hε hε' hx).2 ⟨0, by simpa using h0⟩
    · obtain ⟨b, hb1, hm⟩ := mem_otherCuts.1 hm
      rw [hu] at hm
      fin_cases b
      · exact absurd hm hxl
      · exact absurd rfl hb1
      · obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε' hr hx).1 hm
        rw [abs_lt] at h1 h2
        rcases le_or_gt m (-1) with h' | h'
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast h'
          linarith
        · have : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
          linarith
      · obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_longitudeSystem_iff hε h.lt_half hx).1 hm
        exact hint (by linarith) hm
    · refine mem_otherCuts.2 ⟨3, by decide, ?_⟩
      rw [hu]
      exact (F.squeezedTorus_mem_longitudeSystem_iff hε h.lt_half hx).2 ⟨0, by simpa using h0⟩
  obtain ⟨U, hU, hoU, f₁, f₂, hf₁, hf₂, hf⟩ := hφ.isSplit 1 (F.squeezedTorus ε (0, 0))
  obtain ⟨ρ, hρ, hρ10, hρU⟩ : ∃ ρ > 0, ρ ≤ 1 / 10 ∧ ∀ x : ℝ × ℝ, |x.1| < ρ → |x.2| < ρ →
      F.squeezedTorus ε x ∈ U := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      ((hcont (hlow (0, 0) (by norm_num) (by norm_num)).1).preimage_mem_nhds (hU.mem_nhds hoU))
    refine ⟨min δ (1 / 10), lt_min hδ (by norm_num), min_le_right _ _, fun x h1 h2 => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs, max_lt_iff]
    exact ⟨h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _)⟩
  have hhalf : ∀ (A : Set (ℝ × ℝ)), Convex ℝ A → (∀ x ∈ A, |x.1| < ρ ∧ |x.2| < ρ) →
      ((∀ x ∈ A, x.1 ≠ 0) → ∀ x ∈ A, ∀ y ∈ A,
        f₁ (F.squeezedTorus ε x) = f₁ (F.squeezedTorus ε y)) ∧
      ((∀ x ∈ A, x.2 ≠ 0) → ∀ x ∈ A, ∀ y ∈ A,
        f₂ (F.squeezedTorus ε x) = f₂ (F.squeezedTorus ε y)) := by
    intro A hA hAρ
    have hcA : ContinuousOn (F.squeezedTorus ε) A := fun x hx =>
      (hcont (hlow x (by linarith [(hAρ x hx).1]) (by linarith [(hAρ x hx).2])).1)
        |>.continuousWithinAt
    refine ⟨fun h0 x hx y hy => hA.isPreconnected.constant (hf₁.comp hcA fun w hw => ?_) hx hy,
      fun h0 x hx y hy => hA.isPreconnected.constant (hf₂.comp hcA fun w hw => ?_) hx hy⟩
    · obtain ⟨a, b⟩ := hAρ w hw
      exact ⟨hρU w a b, fun hm => h0 w hw ((hsign w (by linarith) (by linarith)).1.1 hm)⟩
    · obtain ⟨a, b⟩ := hAρ w hw
      refine ⟨hρU w a b, fun hm => h0 w hw ((hsign w (by linarith) (by linarith)).2.1 ?_)⟩
      rw [hother]
      exact hm
  set r := ρ / 2 with hr_def
  have hr0 : 0 < r := half_pos hρ
  have hquad : ∀ a b : ℝ, |a| = r → |b| = r →
      F.squeezedTorus ε (a, b) ∉ (⋃ a, (C' a).union) ∧
        G' (a, b) = f₁ (F.squeezedTorus ε (a, b)) + f₂ (F.squeezedTorus ε (a, b)) := by
    intro a b ha hb
    have h1 := hsign (a, b) (by linarith) (by linarith)
    have hne : ∀ c : ℝ, |c| = r → c ≠ 0 := fun c hc e => by rw [e, abs_zero] at hc; linarith
    have hoff : F.squeezedTorus ε (a, b) ∉ (C' 1).union ∪ otherCuts C' 1 := by
      rintro (hm | hm)
      · exact hne a ha (h1.1.1 (hu 1 ▸ hm))
      · exact hne b hb (h1.2.1 hm)
    refine ⟨union_otherCuts (F := C') (1 : Fin 4) ▸ hoff, ?_⟩
    rw [hG']
    simp only
    rw [hge _ (union_otherCuts (F := C') (1 : Fin 4) ▸ hoff)]
    refine hf _ ⟨hρU _ (by linarith) (by linarith), ?_⟩
    rw [hu, hother] at hoff
    exact hoff
  have habs : |r| = r ∧ |-r| = r := ⟨abs_of_pos hr0, by rw [abs_neg, abs_of_pos hr0]⟩
  have hsq : ∀ x ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, |x.1| < ρ ∧ |x.2| < ρ :=
    fun x hx => ⟨abs_lt.2 hx.1, abs_lt.2 hx.2⟩
  have hcorner : G' (r, r) - G' (-r, r) + G' (-r, -r) - G' (r, -r) = 0 := by
    have right := (hhalf (Ioo 0 ρ ×ˢ Ioo (-ρ) ρ) ((convex_Ioo _ _).prod (convex_Ioo _ _))
      fun x hx => hsq x ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩).1 fun x hx => hx.1.1.ne'
    have left := (hhalf (Ioo (-ρ) 0 ×ˢ Ioo (-ρ) ρ) ((convex_Ioo _ _).prod (convex_Ioo _ _))
      fun x hx => hsq x ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩).1 fun x hx => hx.1.2.ne
    have up := (hhalf (Ioo (-ρ) ρ ×ˢ Ioo 0 ρ) ((convex_Ioo _ _).prod (convex_Ioo _ _))
      fun x hx => hsq x ⟨hx.1, ⟨by linarith [hx.2.1], hx.2.2⟩⟩).2 fun x hx => hx.2.1.ne'
    have down := (hhalf (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) 0) ((convex_Ioo _ _).prod (convex_Ioo _ _))
      fun x hx => hsq x ⟨hx.1, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩).2 fun x hx => hx.2.2.ne
    have p1 : r ∈ Ioo 0 ρ := ⟨hr0, by linarith⟩
    have p2 : -r ∈ Ioo (-ρ) 0 := ⟨by linarith, by linarith⟩
    have p3 : r ∈ Ioo (-ρ) ρ := ⟨by linarith, by linarith⟩
    have p4 : -r ∈ Ioo (-ρ) ρ := ⟨by linarith, by linarith⟩
    rw [(hquad r r habs.1 habs.1).2, (hquad (-r) r habs.2 habs.1).2,
      (hquad (-r) (-r) habs.2 habs.2).2, (hquad r (-r) habs.1 habs.2).2,
      right (r, r) ⟨p1, p3⟩ (r, -r) ⟨p1, p4⟩, left (-r, r) ⟨p2, p3⟩ (-r, -r) ⟨p2, p4⟩,
      up (r, r) ⟨p3, p1⟩ (-r, r) ⟨p4, p1⟩, down (r, -r) ⟨p3, p2⟩ (-r, -r) ⟨p4, p2⟩]
    ring
  have hGpos : ∀ a b : ℝ, |a| = r → |b| = r → 0 ≤ G' (a, b) := fun a b ha hb => by
    rw [hG']
    simp only
    rw [hge _ (hquad a b ha hb).1]
    exact hpos _ (hall ▸ (hquad a b ha hb).1) (hOtorus (a, b) (by simp only; linarith) (by simp only; linarith))
  have hGzero : ∀ x ∈ TorusModel.bands (1 / 8) \ TorusModel.curves (3 / 10), G' x = 0 :=
    (hdom.periodic (by norm_num) (by norm_num) (by norm_num) hz hz0 hr0 (by linarith) hcorner).2
      ⟨hGpos r r habs.1 habs.1, by
        rw [← hdom.periodic_fst _ (-1), ← hdom.periodic_snd _ (-1)]
        refine le_of_le_of_eq (hGpos (-r) (-r) habs.2 habs.2) (congrArg G' ?_)
        ext <;> push_cast <;> ring⟩
  -- everywhere
  intro x hx
  have hxu : x ∉ F.upperSet hε hε' := fun hm => by
    rw [← iUnion_upper hε hε'] at hm
    obtain ⟨a, -, ha⟩ := mem_iUnion₂.1 hm
    exact hx (mem_iUnion.2 ⟨a, ha⟩)
  rw [← hge x (hall ▸ hx)]
  by_cases hxi : x ∈ F.inner
  swap
  · exact hgz (F.base_mem_component_of_notMem_inner hε8 hr hT₃u hxi)
  rcases hxi with hxb | ⟨p, hp, rfl⟩
  · obtain ⟨i, ⟨u, y⟩, hy, rfl⟩ := mem_iUnion.1 hxb
    refine hgz (F.base_mem_component_of_band hε8 hr hT₃u (e := 1 / 2) (by norm_num)
      fun w hw hm => ?_)
    have hw1 : |w| < 1 := by
      have hy' : |y| < 1 / 2 := hy
      rcases uIcc_subset_uIcc (show y ∈ uIcc (-(1 / 2)) (1 / 2 : ℝ) by
        rw [uIcc_of_le (by norm_num)]
        exact ⟨(abs_lt.1 hy').1.le, (abs_lt.1 hy').2.le⟩) right_mem_uIcc hw with hh
      rw [uIcc_of_le (by norm_num)] at hh
      exact abs_lt.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
    obtain ⟨a, ha, ham⟩ := mem_iUnion₂.1 hm
    obtain ⟨v, hv, he⟩ := hlast a ha ham
    exact F.band_ne_torus i (u, w) hw1 v hv he.symm
  · obtain ⟨v, hv⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) p.1
    obtain ⟨v', hv'⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) p.2
    have hs : squeezePair ε (v, v') = p := Prod.ext hv hv'
    have hpr : squeezePair ε (v, v') ∈ cross F.radius := hs.symm ▸ mem_cross.2
      ((mem_cross.1 hp).imp (fun ⟨m, hm⟩ => ⟨m, by linarith⟩) fun ⟨m, hm⟩ => ⟨m, by linarith⟩)
    have he : F.squeezedTorus ε (v, v') = F.torus p := congrArg F.torus hs
    rw [← he]
    by_cases hb : (v, v') ∈ TorusModel.bands (1 / 8)
    · exact hGzero _ ⟨hb, fun hm => hxu (he ▸
        (F.squeezedTorus_mem_upperSet_iff hε h.lt_half hr hpr).2 hm)⟩
    · exact hgz (F.base_mem_component_of_notMem_bands hε8 hr hT₃u hpr hb)

/-- **Nowhere negative multi-periodic domains vanish** when the coarse picture is admissible and
the thin families miss short paths across the lower circles. -/
theorem IsSmall.eq_zero_of_nonneg (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε8 : ε < 1 / 8)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0)
    {G : CutFamily S (Fin (t + 1))} (hG : ∀ k, G.curve k = range (F.lower k)) {C : Set S}
    (hpaths : ∀ k, ∃ (x y : S) (γ : Path x y), range γ ⊆ C ∧
      crossing (G.isCut k) γ = 1 ∧ (∀ j, j ≠ k → crossing (G.isCut j) γ = 0) ∧
      ∀ e, e = x ∨ e = y → e ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem) ∧
        ∀ D, Disjoint D C → ∃ u ∈ Q, u ∈ connectedComponentIn
          ((univ \ (circleSet F.lower ∪ circleSet F.coarseSystem)) \ D) e)
    (hC : Disjoint (F.upperSet hε hε') C) {φ : S → ℤ}
    (hφ : (F.quadruple h hS hc).IsMultiPeriodicDomain φ)
    (hpos : ∀ x ∉ ⋃ a, circleSet (F.families hε hε' a), 0 ≤ φ x) :
    ∀ x ∉ ⋃ a, circleSet (F.families hε hε' a), φ x = 0 :=
  h.eq_zero_of_nonneg_off hS hc hε8 hcoarse hG hpaths hC isClosed_empty (empty_disjoint Q)
    (fun _ => ⟨2 * π / 3, by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      positivity, by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num, by
      rw [show 2 * π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three]
      positivity, fun _ _ => ⟨notMem_empty _, notMem_empty _⟩⟩)
    (fun _ _ _ => notMem_empty _) hφ fun x hx _ => hpos x hx

/-- **Small widths give admissible quadruples** when the coarse picture is admissible, and in
them weighted far points of the coarse picture have total zero on every multi-periodic domain. -/
theorem exists_admissible (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ),
        (F.quadruple h hS hc).IsAdmissible ∧
        ∀ z : Finset S, ↑z ⊆ Q →
          (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
            ∑ p ∈ z, φ p = 0) →
          ∀ φ, (F.quadruple h hS hc).IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0 := by
  have : T2Space S := by infer_instance
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨C, hCc, hCd, hpaths⟩ := F.exists_shortPaths hfar hG
  obtain ⟨δ, hδ, -, -, hCδ⟩ := F.exists_disjoint_thin hCc hCd
  refine ⟨min (δ / 2) (1 / 8), lt_min (half_pos hδ) (by norm_num), fun ε hε hε' hlt h hc => ?_⟩
  obtain ⟨hεδ, hε8⟩ := lt_min_iff.1 hlt
  have hthin : (⋃ i, F.band i '' {p | |p.2| ≤ 2 * ε}) ∪ F.torus '' cross (2 * ε) ⊆
      (⋃ i, F.band i '' {p | |p.2| ≤ δ}) ∪ F.torus '' cross δ := by
    refine union_subset_union (iUnion_mono fun i => image_mono fun p hp => ?_)
      (image_mono fun p hp => ?_)
    · exact le_trans (show |p.2| ≤ 2 * ε from hp) (by linarith)
    · exact mem_cross.2 ((mem_cross.1 hp).imp (fun ⟨m, hm⟩ => ⟨m, by linarith⟩)
        fun ⟨m, hm⟩ => ⟨m, by linarith⟩)
  have hC : Disjoint (F.upperSet hε hε') C := by
    refine Disjoint.union_left (Disjoint.union_left (hCd.symm.mono_left ?_)
      (hCδ.symm.mono_left ((F.middleSystem_subset hε hε').trans hthin)))
      (hCδ.symm.mono_left ((F.longitudeSystem_subset hε).trans hthin))
    rw [circleSet_coarseSystem]
    exact subset_union_left
  refine ⟨?_, fun z hz hsum φ hφ => ?_⟩
  · intro φ hφ ⟨p, hp, hne⟩
    constructor
    · by_contra hneg
      push Not at hneg
      exact hne (neg_eq_zero.1 (h.eq_zero_of_nonneg hS hc hε8 hcoarse hG hpaths hC hφ.neg
        (fun x hx => neg_nonneg.2 (hneg x hx)) p hp))
    · by_contra hneg
      push Not at hneg
      exact hne (h.eq_zero_of_nonneg hS hc hε8 hcoarse hG hpaths hC hφ hneg p hp)
  · obtain ⟨φ', hφ', heq⟩ := h.exists_coarseDomain hS hc hφ
    rw [← hsum φ' hφ']
    exact Finset.sum_congr rfl fun p hp => (heq (hz hp)).symm

end FloerAnalysis.Surgery.TriangleFrame

end
