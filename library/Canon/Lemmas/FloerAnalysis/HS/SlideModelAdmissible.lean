/-
Admissibility of the quadruple of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandPiece
import Canon.Lemmas.FloerAnalysis.HS.PantsPiece
import Canon.Lemmas.FloerAnalysis.HS.SlideModel
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts

/-!
# Admissibility of the quadruple of a handleslide

Fingers of the first family reach the basepoints, so a multi-periodic domain that is non-negative
at their tips has no jump along it.  Outside the core of the model it is then constant and so
zero; in each band and on the pants test points on two fibres, on the axis in the cap and between
the holes kill all other jumps.  Only these test points matter, so the same proof serves for
non-negative polygons with small domains.

## Main results

* `FloerAnalysis.HS.HasTips`: the fingers.
* `FloerAnalysis.HS.SlideModel.eq_zero_of_pants_values`: domains are zero when their values on the
  pants force this there.
* `FloerAnalysis.HS.SlideModel.eq_zero_of_test`: domains non-negative at the test points vanish.
* `FloerAnalysis.HS.SlideModel.isAdmissible`: admissibility.
-/

open Set Filter Topology Function
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.HS

/-- For every circle of the first family and each sign a path from a basepoint to a point of `Q`
off that family misses all the others and crosses this circle once with that sign, and the other
circles of its family zero times. -/
def HasTips (M : MultiDiagram 4) (Q : Set M.Surface) : Prop :=
  ∃ F : CutFamily M.Surface (Fin M.d), F.union = (⋃ c, range (M.curve 0 c)) ∧ Disjoint Q F.union ∧
    ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ m, ∃ y ∈ Q, ∃ γ : Path (M.w m) y,
      (∀ t, ∀ a : Fin 4, a ≠ 0 → ∀ c, γ t ∉ range (M.curve a c)) ∧
      crossing (F.isCut i) γ = e ∧ ∀ l, l ≠ i → crossing (F.isCut l) γ = 0

namespace SlideModel

variable {M : MultiDiagram 4}

/-- **Vanishing from the values on the pants.**  A multi-periodic domain that is non-negative at
the tips and near the test points of the bands is zero off all the circles when all combinations
of the discs on the pants with its values, zero near the rims, are trivial. -/
theorem eq_zero_of_pants_values (h : SlideModel M) {Q : Set M.Surface} (ht : HasTips M Q)
    {φ : M.Surface → ℤ} (hφ : M.IsMultiPeriodicDomain φ) (hQ : ∀ q ∈ Q, 0 ≤ φ q)
    (hband : ∀ l, ∀ θ ∈ ({h.angle₀ l, h.angle₁ l} : Set ℝ), ∀ y ∈ Ioo (-1 : ℝ) 1,
      (∀ c, y ≠ h.height l c θ) →
        ∀ᶠ x in 𝓝 (h.band l (θ, y)), x ∉ ⋃ a, ⋃ c, range (M.curve a c) → 0 ≤ φ x)
    (hpants : ∀ (n : Fin 3 ⊕ Fin 2 ⊕ Unit → ℤ) (e : ℤ),
      (∀ z ∈ h.window, (∀ c, roundForm
          (h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2)
          (h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2) z ≠ 0) →
        ∀ P : ℤ → Prop,
          (∀ᶠ y in 𝓝 (h.chart z), y ∉ ⋃ a, ⋃ c, range (M.curve a c) → P (φ y)) →
          P (e + ∑ c, n c * if roundForm
            (h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2)
            (h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2) z < 0
            then 1 else 0)) →
      (∀ x ∈ ({h.mark 0, h.mark 2, h.mark 4} : Set ℝ),
        ∀ᶠ y in 𝓝 (h.chart x), y ∉ ⋃ a, ⋃ c, range (M.curve a c) → φ y = 0) →
      ∀ c, n c = 0)
    {p : M.Surface} (hp : p ∉ ⋃ a, ⋃ c, range (M.curve a c)) : φ p = 0 := by
  classical
  have : LocallyConnectedSpace M.Surface := ChartedSpace.locallyConnectedSpace ℂ M.Surface
  obtain ⟨F₀, hF₀, hQF, htips⟩ := ht
  choose C hC using fun a => exists_cutFamily_of_circles (M.curve_isSmoothEmbedding a)
    (M.curve_disjoint a)
  set F : Fin 4 → CutFamily M.Surface (Fin M.d) := Function.update C 0 F₀ with hF
  have hFu : ∀ a, (F a).union = ⋃ c, range (M.curve a c) := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · rwa [hF, update_self]
    · rw [hF, update_of_ne ha, CutFamily.union]
      exact iUnion_congr (hC a)
  have hFc : ∀ a, a ≠ 0 → ∀ c, (F a).curve c = range (M.curve a c) := fun a ha c => by
    rw [hF, update_of_ne ha]
    exact hC a c
  have hall : (⋃ a, (F a).union) = ⋃ a, ⋃ c, range (M.curve a c) := iUnion_congr hFu
  have hother : ∀ a, otherCuts F a = ⋃ b ∈ {b | b ≠ a}, ⋃ c, range (M.curve b c) := fun a => by
    simp only [otherCuts, hFu]
  have hX : CrossesSeparately F := by
    intro a a' hne x hx
    rw [hFu, hFu] at hx
    refine ⟨?_, fun b hb hb' hxb => ?_⟩
    · rw [hFu, hother]
      exact M.exists_isCrossingChart a ⟨hx.1, mem_iUnion₂.2 ⟨a', hne.symm, hx.2⟩⟩
    · rw [hFu] at hxb
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hx.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hx.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hxb
      exact (M.no_triple_point a a' b hne hb'.symm hb.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N, L, hL⟩ := exists_multiLift hX (b := range M.w) (φ := φ) fun a => by
    rw [hFu, hother]
    exact hφ a
  have hw : ∀ m, M.w m ∉ ⋃ a, (F a).union := fun m hm => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact M.w_notMem m a (hFu a ▸ ha)
  have hwz : ∀ m, φ (M.w m) = 0 := fun m => (hφ 0).2.1 _ (mem_range_self m)
  -- no jump along the first family
  have hN0 : N 0 = 0 := by
    have hF0 : F 0 = F₀ := update_self ..
    refine coeff_eq_zero_of_tips hL fun i e he => ?_
    obtain ⟨m, y, hy, γ, hγ, hi, hl⟩ := htips i e he
    have hγo : ∀ t, γ t ∉ otherCuts F 0 := fun t hm => by
      rw [hother] at hm
      obtain ⟨a, ha, hm⟩ := mem_iUnion₂.1 hm
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact hγ t a ha c hc
    refine ⟨M.w m, y, hw m, fun hm => ?_, hwz m, hQ y hy, γ, hγo, ?_, fun l hli => ?_⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hm
      rcases eq_or_ne a 0 with rfl | hne
      · exact disjoint_left.1 hQF hy (hF0 ▸ ha)
      · have h1 := hγo 1
        rw [Path.target] at h1
        exact h1 (mem_otherCuts.2 ⟨a, hne, ha⟩)
    · rwa [hF0]
    · rw [hF0]; exact hl l hli
  -- zero outside the core
  have hzero : ∀ x, x ∉ h.core → ∀ᶠ y in 𝓝 x, y ∉ ⋃ a, (F a).union → φ y = 0 := by
    intro x hx
    obtain ⟨m, hm⟩ := h.exists_w x hx
    set T := connectedComponentIn h.coreᶜ x
    have hT : IsOpen T := h.isClosed_core.isOpen_compl.connectedComponentIn
    have hmiss : ∀ a c, N a c ≠ 0 → Disjoint ((F a).curve c) T := fun a c hN => by
      have ha : a ≠ 0 := fun e => hN (by rw [e, hN0]; rfl)
      rw [hFc a ha c]
      exact disjoint_left.2 fun y hy hyT =>
        connectedComponentIn_subset _ _ hyT (h.curve_subset a ha c hy)
    obtain ⟨n, e, -, hφT⟩ := exists_eq_sum_indicator hL hT isPreconnected_connectedComponentIn
      (g := fun _ _ _ => 0) (fun a c hN => isSideIndicator_zero (hmiss a c hN)) fun a c hN => by
        rw [disjoint_iff_inter_eq_empty.1 (hmiss a c hN)]
        exact isPreconnected_empty
    have he := hφT _ hm (hw m)
    filter_upwards [hT.mem_nhds (mem_connectedComponentIn hx)] with y hy hyD
    have := hφT y hy hyD
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this he
    rw [this, ← he, hwz m]
  -- what enters the window of the pants or a band
  have hclass : ∀ a : Fin 4, a ≠ 0 → ∀ c, (c = h.kept ∨ c = h.slid) →
      (F a).curve c ⊆ h.chart '' h.window := by
    intro a ha c hc
    obtain ⟨s, hs⟩ : ∃ s, pantsIndex h.kept h.slid s = (a, c) := by
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ha
      rcases hc with rfl | rfl
      · exact ⟨Sum.inl k, rfl⟩
      · fin_cases k
        exacts [⟨Sum.inr (Sum.inl 0), rfl⟩, ⟨Sum.inr (Sum.inr ()), rfl⟩,
          ⟨Sum.inr (Sum.inl 1), rfl⟩]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hs
    rw [hFc a ha c, ← show (pantsIndex h.kept h.slid s).1 = a from h1,
      ← show (pantsIndex h.kept h.slid s).2 = c from h2, h.range_circle]
    exact image_mono (h.circle_subset s)
  have hgraph : ∀ a : Fin 4, a ≠ 0 → ∀ l : {l // l ≠ h.kept ∧ l ≠ h.slid},
      (F a).curve l.1 ⊆ h.band l '' bandStrip := by
    intro a ha l
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ha
    rw [hFc _ ha, h.range_graph]
    exact range_subset_iff.2 fun θ => mem_image_of_mem _ ⟨mem_univ _,
      by linarith [(abs_lt.1 (h.abs_height l k θ)).1],
      by linarith [(abs_lt.1 (h.abs_height l k θ)).2]⟩
  -- the bands
  have hNband : ∀ (l : {l // l ≠ h.kept ∧ l ≠ h.slid}) (k : Fin 3), N k.succ l.1 = 0 := by
    intro l
    refine coeff_eq_zero_of_band h.isBandSystem hL (s := fun k : Fin 3 => (k.succ, l.1))
      (fun k k' e => Fin.succ_injective _ (congrArg Prod.fst e)) (f := h.height l)
      (h.continuous_height l) (h.periodic_height l)
      (fun c θ => ⟨by linarith [(abs_lt.1 (h.abs_height l c θ)).1],
        by linarith [(abs_lt.1 (h.abs_height l c θ)).2]⟩)
      (fun c => (hFc _ (Fin.succ_ne_zero c) _).trans (h.range_graph l c)) ?_
      (lo := (0, -(3 / 4))) (hi := (0, 3 / 4)) ⟨mem_univ _, by norm_num⟩ ⟨mem_univ _, by norm_num⟩
      (fun c => by linarith [(abs_lt.1 (h.abs_height l c 0)).1])
      (fun c => by linarith [(abs_lt.1 (h.abs_height l c 0)).2])
      (hzero _ (h.edge_notMem l).2) (hzero _ (h.edge_notMem l).1) (h.injective_height l)
      (h.reversed_height l) (by rw [hall]; exact hband l)
    intro a c hc
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl (by rw [hN0]; rfl)
    refine Or.inr ?_
    by_cases hcp : c = h.kept ∨ c = h.slid
    · exact (h.disjoint l).symm.mono_left (hclass a ha c hcp)
    obtain ⟨h1, h2⟩ := not_or.1 hcp
    refine Disjoint.mono_left (hgraph a ha ⟨c, h1, h2⟩) ?_
    have hne : (⟨c, h1, h2⟩ : {l // l ≠ h.kept ∧ l ≠ h.slid}) ≠ l := by
      rintro rfl
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ha
      exact hc ⟨k, rfl⟩
    rintro _ hs hs' x hx
    obtain ⟨u, hu, rfl⟩ := hs hx
    obtain ⟨v, hv, he⟩ := hs' hx
    exact hne (h.isBandSystem.eq_of_apply_eq _ _ u v hu hv he.symm).1
  -- the pants
  have hNpants : ∀ c, N (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 = 0 := by
    have hinj : Injective (pantsIndex h.kept h.slid) := by
      rintro (k | k | ⟨⟩) (k' | k' | ⟨⟩) e <;>
        simp only [pantsIndex, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e
      all_goals first
        | rfl
        | exact absurd e.2 h.kept_ne
        | exact absurd e.2.symm h.kept_ne
        | exact congrArg Sum.inl (Fin.succ_injective _ e.1)
        | (fin_cases k <;> fin_cases k' <;> first | rfl | exact absurd e.1 (by decide))
        | (fin_cases k <;> exact absurd e.1 (by decide))
        | (fin_cases k' <;> exact absurd e.1 (by decide))
    have hne : ∀ c, (pantsIndex h.kept h.slid c).1 ≠ 0 := by
      rintro (k | k | ⟨⟩)
      · exact Fin.succ_ne_zero k
      · fin_cases k <;> simp [pantsIndex]
      · simp [pantsIndex]
    have hrest : ∀ a c, (a, c) ∉ range (pantsIndex h.kept h.slid) →
        N a c = 0 ∨ Disjoint ((F a).curve c) (h.chart '' h.window) := by
      intro a c hc
      rcases eq_or_ne a 0 with rfl | ha
      · exact Or.inl (by rw [hN0]; rfl)
      refine Or.inr ?_
      by_cases hcp : c = h.kept ∨ c = h.slid
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ha
        rcases hcp with rfl | rfl
        · exact absurd ⟨Sum.inl k, rfl⟩ hc
        · fin_cases k
          exacts [absurd ⟨Sum.inr (Sum.inl 0), rfl⟩ hc, absurd ⟨Sum.inr (Sum.inr ()), rfl⟩ hc,
            absurd ⟨Sum.inr (Sum.inl 1), rfl⟩ hc]
      obtain ⟨h1, h2⟩ := not_or.1 hcp
      exact (h.disjoint ⟨c, h1, h2⟩).mono_left (hgraph a ha ⟨c, h1, h2⟩)
    obtain ⟨n, e, hn, hval⟩ := exists_values_of_pants hL h.isDisc h.isOpen_window
      h.isPreconnected_window h.window_subset hinj h.left_lt_right
      (fun c => (hFc _ (hne c) _).trans (h.range_circle c)) h.circle_subset hrest
    exact fun c => (hn c).1 (hpants n e
        (fun z hz hz' P hP => hval z hz hz' P (hall ▸ hP))
        (fun x hx => hall ▸ hzero _ (h.rim_notMem x hx)) c)
  have hNall : ∀ a c, N a c = 0 := by
    intro a c
    rcases eq_or_ne a 0 with rfl | ha
    · rw [hN0]; rfl
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 ha
    by_cases hcp : c = h.kept ∨ c = h.slid
    · rcases hcp with rfl | rfl
      · exact hNpants (Sum.inl k)
      · fin_cases k
        exacts [hNpants (Sum.inr (Sum.inl 0)), hNpants (Sum.inr (Sum.inr ())),
          hNpants (Sum.inr (Sum.inl 1))]
    · exact hNband ⟨c, not_or.1 hcp⟩ k
  obtain ⟨n, e, hn, hφe⟩ := exists_eq_sum_indicator hL isOpen_univ isPreconnected_univ
    (g := fun _ _ _ => 0) (fun a c hN => absurd (hNall a c) hN)
    fun a c hN => absurd (hNall a c) hN
  obtain ⟨m, -⟩ := (M.component 0 p fun hp0 => hp (mem_iUnion.2 ⟨0, hp0⟩)).exists
  have he := hφe _ (mem_univ _) (hw m)
  have hpe := hφe p (mem_univ _) (hall ▸ hp)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at he hpe
  rw [hpe, ← he, hwz m]

/-- **Vanishing from test points.**  A multi-periodic domain that is non-negative at the tips and
near the test points of the bands and of the axis is zero off all the circles. -/
theorem eq_zero_of_test (h : SlideModel M) {Q : Set M.Surface} (ht : HasTips M Q)
    {φ : M.Surface → ℤ} (hφ : M.IsMultiPeriodicDomain φ) (hQ : ∀ q ∈ Q, 0 ≤ φ q)
    (hband : ∀ l, ∀ θ ∈ ({h.angle₀ l, h.angle₁ l} : Set ℝ), ∀ y ∈ Ioo (-1 : ℝ) 1,
      (∀ c, y ≠ h.height l c θ) →
        ∀ᶠ x in 𝓝 (h.band l (θ, y)), x ∉ ⋃ a, ⋃ c, range (M.curve a c) → 0 ≤ φ x)
    (hpants : ∀ x ∈ Icc (h.mark 0) (h.mark 1) ∪ Icc (h.mark 2) (h.mark 4) ∪
        Icc (h.mark 5) (h.mark 6),
      (∀ c, x ≠ h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ∧
        x ≠ h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2) →
        ∀ᶠ y in 𝓝 (h.chart x), y ∉ ⋃ a, ⋃ c, range (M.curve a c) → 0 ≤ φ y)
    {p : M.Surface} (hp : p ∉ ⋃ a, ⋃ c, range (M.curve a c)) : φ p = 0 := by
  refine h.eq_zero_of_pants_values ht hφ hQ hband (fun n e hval hrim => ?_) hp
  have hold : ∀ k : Fin 2, (![1, 3] k : Fin 4) = 1 ∨ (![1, 3] k : Fin 4) = 3 := by decide
  obtain ⟨m01, m23, m34, m45, m56⟩ := h.mark_lt
  refine eq_zero_of_pants_axis h.left_lt_right hval h.injective_kept (fun k k' e => ?_) h.order_kept
    (fun k k' => h.order_old _ _ (hold k) (hold k'))
    (fun k => h.left_kept _ (Fin.succ_ne_zero k)) (fun k => h.right_kept _ (Fin.succ_ne_zero k))
    (fun k => h.left_old _ (hold k)) (fun k => h.right_old _ (hold k)) m01 h.mark_slid.1
    h.mark_slid.2.1 m23 m34 m45 m56 h.mark_slid.2.2 h.axis_subset hrim hpants
  fin_cases k <;> fin_cases k' <;> first
    | rfl
    | exact absurd e h.left_old_ne
    | exact absurd e h.left_old_ne.symm

/-- **The quadruple of a handleslide is admissible.** -/
theorem isAdmissible (h : SlideModel M) {Q : Set M.Surface} (ht : HasTips M Q)
    (hQ : Disjoint Q (⋃ a, ⋃ c, range (M.curve a c))) : M.IsAdmissible := by
  have key : ∀ φ, M.IsMultiPeriodicDomain φ →
      (∀ x ∉ ⋃ a, ⋃ c, range (M.curve a c), 0 ≤ φ x) →
      ∀ x ∉ ⋃ a, ⋃ c, range (M.curve a c), φ x = 0 := fun φ hφ hpos x hx =>
    h.eq_zero_of_test ht hφ (fun q hq => hpos q (disjoint_left.1 hQ hq))
      (fun _ _ _ _ _ _ => Eventually.of_forall hpos) (fun _ _ _ => Eventually.of_forall hpos) hx
  intro φ hφ ⟨p, hp, hne⟩
  by_contra hcon
  rcases not_and_or.1 hcon with hle | hge
  · have hneg : M.IsMultiPeriodicDomain (-φ) := fun i => (hφ i).neg
    exact hne (neg_eq_zero.1 (key (-φ) hneg
      (fun x hx => neg_nonneg.2 (not_lt.1 fun h' => hle ⟨x, hx, h'⟩)) p hp))
  · exact hne (key φ hφ (fun x hx => not_lt.1 fun h' => hge ⟨x, hx, h'⟩) p hp)

end SlideModel

end FloerAnalysis.HS
