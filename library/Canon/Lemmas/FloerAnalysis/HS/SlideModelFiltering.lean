/-
Points that filter the first pair of a handleslide filter the quadruple.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandPiece
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.HS.CutRelations
import Canon.Lemmas.FloerAnalysis.HS.PlaneEmbedding
import Canon.Lemmas.FloerAnalysis.HS.SlideBase
import Canon.Lemmas.FloerAnalysis.HS.SlideModel
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts

/-!
# Filtering the quadruple of a handleslide

In the model every circle of the last two families bounds with circles of the second one a
region inside a band or inside the pants: two graphs bound a part of their band, two translates a
part of the pants, and the slid circle bounds one with the old and the kept circle.  Outside these
regions a multi-periodic domain is therefore a periodic domain of the first two families, and
points there that filter this pair filter the quadruple.

## Main results

* `FloerAnalysis.HS.SlideModel.exists_band_relation`, `exists_pants_relation`: the relations.
* `FloerAnalysis.HS.SlideModel.sum_eq_zero`: the filtering.
-/

open Set Filter Topology Function
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.HS

/-- A multi-periodic domain of four families has a lift by cut functions of their circles. -/
theorem exists_cutLift {M : MultiDiagram 4} {φ : M.Surface → ℤ} (hφ : M.IsMultiPeriodicDomain φ) :
    ∃ (F : Fin 4 → CutFamily M.Surface (Fin M.d)) (N : Fin 4 → Fin M.d → ℤ) (L : C(M.Surface, ℝ)),
      (∀ a c, (F a).curve c = range (M.curve a c)) ∧
        ∀ x ∉ ⋃ a, (F a).union, L x = φ x + ∑ a, (F a).combo (N a) x := by
  have : LocallyConnectedSpace M.Surface := ChartedSpace.locallyConnectedSpace ℂ M.Surface
  choose F hF using fun a => exists_cutFamily_of_circles (M.curve_isSmoothEmbedding a)
    (M.curve_disjoint a)
  have hFu : ∀ a, (F a).union = ⋃ c, range (M.curve a c) := fun a => iUnion_congr (hF a)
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
  exact ⟨F, N, L, hF, hL⟩

/-- A disc whose diameter contains that of another contains it. -/
theorem roundForm_neg_of_subset {a b c d : ℝ} (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) {z : ℂ}
    (h : roundForm a b z < 0) : roundForm c d z < 0 := by
  rw [roundForm_eq] at h ⊢
  have h1 : a < z.re := by nlinarith [sq_nonneg z.im]
  have h2 : z.re < b := by nlinarith [sq_nonneg z.im]
  nlinarith

/-- Discs with separated diameters are disjoint. -/
theorem roundForm_nonneg_of_lt {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : b ≤ c ∨ d ≤ a) {z : ℂ} (hz : roundForm a b z < 0) : 0 ≤ roundForm c d z := by
  rw [roundForm_eq] at hz ⊢
  have h1 : a < z.re := by nlinarith [sq_nonneg z.im]
  have h2 : z.re < b := by nlinarith [sq_nonneg z.im]
  rcases h with h | h <;> nlinarith [sq_nonneg z.im]

namespace SlideModel

variable {M : MultiDiagram 4} {F : Fin 4 → CutFamily M.Surface (Fin M.d)}

/-- In a band a graph of the last two families is related to the graph of the second. -/
theorem exists_band_relation (h : SlideModel M)
    (hF : ∀ a c, (F a).curve c = range (M.curve a c)) (l : {l : Fin M.d // l ≠ h.kept ∧ l ≠ h.slid})
    {k : Fin 3} (hk : k ≠ 0) :
    ∃ (r : Fin 4 → Fin M.d → ℤ) (G : M.Surface → ℤ), HasCutRelation F r G ∧
      r k.succ l.1 = 1 ∧ (∀ a i, a ≠ 1 → (a, i) ≠ (k.succ, l.1) → r a i = 0) ∧
      ∀ x ∉ h.band l '' bandStrip, x ∉ ⋃ a, (F a).union → G x = 0 := by
  set Kl := h.band l '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) with hKl
  have hbox : ∀ p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2), p ∈ bandStrip :=
    fun p hp => ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hKc : IsClosed Kl :=
    ((isCompact_Icc.prod isCompact_Icc).image (h.isBandSystem.continuous l)).isClosed
  have hKT : Kl ⊆ h.band l '' bandStrip := image_mono hbox
  set s : Fin 2 → Fin 4 × Fin M.d := ![(k.succ, l.1), (1, l.1)] with hs
  set t : Fin 2 → Fin 3 := ![k, 0] with ht
  have hst : ∀ c, s c = ((t c).succ, l.1) := fun c => by fin_cases c <;> simp [hs, ht]
  have hsinj : Injective s := fun c c' e => by
    rw [hst, hst, Prod.mk.injEq] at e
    have := Fin.succ_injective _ e.1
    fin_cases c <;> fin_cases c' <;> simp_all
  have hcurve : ∀ c, (F (s c).1).curve (s c).2 =
      range fun θ => h.band l (θ, h.height l (t c) θ) := fun c => by
    rw [hst, hF, h.range_graph]
  have hbd : ∀ c θ, h.height l c θ ∈ Ioo (-1 : ℝ) 1 := fun c θ =>
    ⟨by linarith [(abs_lt.1 (h.abs_height l c θ)).1],
      by linarith [(abs_lt.1 (h.abs_height l c θ)).2]⟩
  have hz : ∀ x ∈ h.band l '' bandStrip, x ∉ Kl →
      ∑ c, ![(1 : ℤ), -1] c * belowGraph h.band l (h.height l (t c)) x = 0 := by
    rintro _ ⟨⟨θ, y⟩, hp, rfl⟩ hxK
    have hy : ¬|y| ≤ 1 / 2 := fun hy => hxK ⟨(toIcoMod Real.two_pi_pos 0 θ, y),
      ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ), abs_le.1 hy⟩, by
        have hper := (h.isBandSystem.periodic l y).sub_zsmul_eq (x := θ)
          (toIcoDiv Real.two_pi_pos 0 θ)
        simpa only [toIcoMod] using hper⟩
    simp only [Fin.sum_univ_two, belowGraph_apply h.isBandSystem (h.periodic_height l _) hp]
    have h1 := abs_lt.1 (h.abs_height l (t 0) θ)
    have h2 := abs_lt.1 (h.abs_height l (t 1) θ)
    rcases lt_abs.1 (not_le.1 hy) with hy | hy
    · simp [(show ¬y < h.height l (t 0) θ by linarith [h1.2]),
        (show ¬y < h.height l (t 1) θ by linarith [h2.2])]
    · simp [(show y < h.height l (t 0) θ by linarith [h1.1]),
        (show y < h.height l (t 1) θ by linarith [h2.1])]
  obtain ⟨r, G, hrel, hr1, hr0, hG⟩ := exists_hasCutRelation (F := F)
    (h.isBandSystem.isOpen_image l bandStrip (isOpen_univ.prod isOpen_Ioo) subset_rfl) hKc hKT
    hsinj (fun c => (hcurve c).symm ▸ range_subset_iff.2 fun θ =>
      mem_image_of_mem _ ⟨mem_univ _, hbd (t c) θ⟩)
    (g := fun c => belowGraph h.band l (h.height l (t c)))
    (fun c => (hcurve c).symm ▸ isSideIndicator_belowGraph h.isBandSystem
      (h.periodic_height l _) (h.continuous_height l _) (hbd _))
    (k := ![1, -1]) (c₀ := 0) rfl fun x hx hxK _ => hz x hx hxK
  refine ⟨r, G, hrel, hr1, fun a i ha hai => hr0 a i ?_, fun x hx => hG x fun hx' => hx (hKT hx')⟩
  rintro ⟨c, hc⟩
  fin_cases c
  · exact hai hc.symm
  · exact ha (congrArg Prod.fst hc).symm

/-- On the pants circles whose insides cancel outside a shape in the window are related. -/
theorem exists_pants_relation (h : SlideModel M)
    (hF : ∀ a c, (F a).curve c = range (M.curve a c)) {p : PantsShape} (hp : p.pants ⊆ h.window)
    {ν : Type*} [Fintype ν] {t : ν → Fin 3 ⊕ Fin 2 ⊕ Unit}
    (hs : Injective fun c => pantsIndex h.kept h.slid (t c)) {k : ν → ℤ} {c₀ : ν} (h₀ : k c₀ = 1)
    (hother : ∀ c, c ≠ c₀ → (pantsIndex h.kept h.slid (t c)).1 = 1)
    (hzero : ∀ z ∉ p.pants, ∑ c, k c * (if roundForm
      (h.leftEnd (pantsIndex h.kept h.slid (t c)).1 (pantsIndex h.kept h.slid (t c)).2)
      (h.rightEnd (pantsIndex h.kept h.slid (t c)).1 (pantsIndex h.kept h.slid (t c)).2) z < 0
        then 1 else 0) = 0) :
    ∃ (r : Fin 4 → Fin M.d → ℤ) (G : M.Surface → ℤ), HasCutRelation F r G ∧
      r (pantsIndex h.kept h.slid (t c₀)).1 (pantsIndex h.kept h.slid (t c₀)).2 = 1 ∧
      (∀ a i, a ≠ 1 → (a, i) ≠ pantsIndex h.kept h.slid (t c₀) → r a i = 0) ∧
      ∀ x ∉ h.chart '' h.window, x ∉ ⋃ a, (F a).union → G x = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hc := fun c => h.circle_subset (t c)
  have hKc : IsClosed (h.chart '' p.pants) := (p.isCompact_pants.image_of_continuousOn
    (h.isDisc.contMDiffOn.continuousOn.mono (hp.trans h.window_subset))).isClosed
  obtain ⟨r, G, hrel, hr1, hr0, hG⟩ := exists_hasCutRelation (F := F)
    (h.isDisc.isOpen_image h.isOpen_window h.window_subset) hKc (image_mono hp) hs
    (fun c => by rw [hF, h.range_circle]; exact image_mono (hc c))
    (g := fun c => insideIndicator h.chart h.domain
      (h.leftEnd (pantsIndex h.kept h.slid (t c)).1 (pantsIndex h.kept h.slid (t c)).2)
      (h.rightEnd (pantsIndex h.kept h.slid (t c)).1 (pantsIndex h.kept h.slid (t c)).2))
    (fun c => by
      rw [hF, h.range_circle, ← inter_eq_left.2 ((hc c).trans h.window_subset)]
      exact isSideIndicator_insideIndicator h.isDisc h.isOpen_window h.window_subset
        (h.left_lt_right (t c)))
    (k := k) (c₀ := c₀) h₀ (by
      rintro _ ⟨z, hz, rfl⟩ hzK -
      simp only [insideIndicator_apply h.isDisc.injOn (h.window_subset hz)]
      exact hzero z fun hz' => hzK (mem_image_of_mem _ hz'))
  refine ⟨r, G, hrel, hr1, fun a i ha hai => hr0 a i ?_,
    fun x hx => hG x fun hx' => hx (image_mono hp hx')⟩
  rintro ⟨c, hc⟩
  rcases eq_or_ne c c₀ with rfl | hne
  · exact hai hc.symm
  · exact ha ((congrArg Prod.fst hc).symm.trans (hother c hne))

/-- **Filtering.**  Let a shape in the window have its holes inside the old and kept translates,
with the slid circle cutting nothing from the first hole, and its outer circle round all circles.
Points outside the window and the bands, off the first family, that filter the pair of the first
two families filter all multi-periodic domains, if the basepoints lie outside too. -/
theorem sum_eq_zero (h : SlideModel M) {p : PantsShape} (hp : p.pants ⊆ h.window)
    (hout : ∀ c : Fin 3 ⊕ Fin 2 ⊕ Unit,
      p.outLeft ≤ h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ∧
      h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2 ≤ p.outRight)
    (hold : ∀ a, a = 1 ∨ a = 3 →
      h.leftEnd a h.slid ≤ p.oldLeft ∧ p.oldRight ≤ h.rightEnd a h.slid)
    (hslid : h.leftEnd 2 h.slid ≤ p.oldLeft)
    (hkept : ∀ a, a ≠ 0 → h.leftEnd a h.kept ≤ p.keptLeft ∧ p.keptRight ≤ h.rightEnd a h.kept)
    {u : Finset M.Surface} (hu : ∀ x ∈ u, x ∉ ⋃ c, range (M.curve 0 c))
    (hoff : ∀ x ∈ range M.w ∪ (u : Set M.Surface),
      x ∉ h.chart '' h.window ∧ ∀ l, x ∉ h.band l '' bandStrip)
    (hv : (M.pair 0 1 (by decide)).VanishesOnPeriodic u) {φ : M.Surface → ℤ}
    (hφ : M.IsMultiPeriodicDomain φ) : ∑ x ∈ u, φ x = 0 := by
  obtain ⟨F, N, L, hF, hL⟩ := exists_cutLift hφ
  have hFu : ∀ a, (F a).union = ⋃ c, range (M.curve a c) := fun a => iUnion_congr (hF a)
  obtain ⟨-, m23, m34, m45, m56⟩ := h.mark_lt
  -- the position of the holes
  have hk := fun a ha => (h.left_kept a ha).1
  have hk' := fun a ha => (h.right_kept a ha).2
  have hob := fun a ha => (h.right_old a ha).2
  have hcases : ∀ z ∉ p.pants,
      (∀ c, ¬roundForm (h.leftEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2)
        (h.rightEnd (pantsIndex h.kept h.slid c).1 (pantsIndex h.kept h.slid c).2) z < 0) ∨
      ((∀ a, a = 1 ∨ a = 3 → roundForm (h.leftEnd a h.slid) (h.rightEnd a h.slid) z < 0) ∧
        roundForm (h.leftEnd 2 h.slid) (h.rightEnd 2 h.slid) z < 0 ∧
        ∀ a, a ≠ 0 → ¬roundForm (h.leftEnd a h.kept) (h.rightEnd a h.kept) z < 0) ∨
      ((∀ a, a = 1 ∨ a = 3 → ¬roundForm (h.leftEnd a h.slid) (h.rightEnd a h.slid) z < 0) ∧
        roundForm (h.leftEnd 2 h.slid) (h.rightEnd 2 h.slid) z < 0 ∧
        ∀ a, a ≠ 0 → roundForm (h.leftEnd a h.kept) (h.rightEnd a h.kept) z < 0) := by
    intro z hz
    have o1 := hold 1 (Or.inl rfl); have k1 := hkept 1 (by decide)
    have := p.old_lt; have := p.kept_lt
    have := h.mark_slid.2.1; have := h.mark_slid.2.2
    simp only [PantsShape.pants, roundPants, mem_ofPred_eq, not_and_or, not_le] at hz
    rcases hz with hz | hz | hz
    · refine Or.inl fun c hc => ?_
      have := roundForm_neg_of_subset (h.left_lt_right c).le (hout c).1 (hout c).2 hc
      linarith
    · refine Or.inr (Or.inl ⟨fun a ha =>
          roundForm_neg_of_subset p.old_lt.le (hold a ha).1 (hold a ha).2 hz,
        roundForm_neg_of_subset p.old_lt.le hslid (by
          linarith [o1.2, hob 1 (Or.inl rfl), hk 1 (by decide), hk' 1 (by decide), k1.1, k1.2])
          hz, fun a ha hzk => ?_⟩)
      have := roundForm_nonneg_of_lt (a := h.leftEnd a h.kept) (b := h.rightEnd a h.kept)
        (c := p.oldLeft) (d := p.oldRight)
        (by linarith [(hkept a ha).1, (hkept a ha).2]) p.old_lt.le
        (Or.inr (by linarith [hk a ha, o1.2, hob 1 (Or.inl rfl)])) hzk
      linarith
    · refine Or.inr (Or.inr ⟨fun a ha hzo => ?_, roundForm_neg_of_subset p.kept_lt.le
        (by linarith [hk 1 (by decide), k1.1]) (by linarith [hk' 1 (by decide), k1.2]) hz,
        fun a ha => roundForm_neg_of_subset p.kept_lt.le (hkept a ha).1 (hkept a ha).2 hz⟩)
      have := roundForm_nonneg_of_lt (a := h.leftEnd a h.slid) (b := h.rightEnd a h.slid)
        (c := p.keptLeft) (d := p.keptRight)
        (by linarith [(hold a ha).1, (hold a ha).2]) p.kept_lt.le
        (Or.inl (by linarith [hk 1 (by decide), k1.1, hob a ha])) hzo
      linarith
  -- the relations
  have hrel : ∀ a i, a ≠ (0 : Fin 4) → a ≠ 1 → N a i ≠ 0 →
      ∃ (r : Fin 4 → Fin M.d → ℤ) (g : M.Surface → ℤ), HasCutRelation F r g ∧ r a i = 1 ∧
        (∀ a' i', a' ≠ 1 → (a', i') ≠ (a, i) → r a' i' = 0) ∧
        ∀ x ∈ range M.w ∪ (u : Set M.Surface), x ∉ ⋃ a, (F a).union → g x = 0 := by
    intro a i h0 h1 _
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 h0
    have hk0 : k ≠ 0 := fun e => h1 (e ▸ rfl)
    by_cases hi : i = h.kept ∨ i = h.slid
    swap
    · obtain ⟨r, G, hr, hr1, hr0, hG⟩ := h.exists_band_relation hF ⟨i, not_or.1 hi⟩ hk0
      exact ⟨r, G, hr, hr1, hr0, fun x hx => hG x ((hoff x hx).2 _)⟩
    suffices ∃ (r : Fin 4 → Fin M.d → ℤ) (g : M.Surface → ℤ), HasCutRelation F r g ∧
        r k.succ i = 1 ∧ (∀ a' i', a' ≠ 1 → (a', i') ≠ (k.succ, i) → r a' i' = 0) ∧
        ∀ x ∉ h.chart '' h.window, x ∉ ⋃ a, (F a).union → g x = 0 by
      obtain ⟨r, g, hr, hr1, hr0, hg⟩ := this
      exact ⟨r, g, hr, hr1, hr0, fun x hx => hg x (hoff x hx).1⟩
    rcases hi with rfl | rfl
    · refine h.exists_pants_relation hF hp (t := ![Sum.inl k, Sum.inl 0]) (c₀ := 0) (k := ![1, -1])
        ?_ rfl ?_ fun z hz => ?_
      · intro c c' e
        fin_cases c <;> fin_cases c' <;> first | rfl | simp [pantsIndex, h1, Ne.symm h1] at e
      · intro c hc
        fin_cases c <;> first | rfl | exact absurd rfl hc
      · have hs : k.succ ≠ 0 := Fin.succ_ne_zero k
        rcases hcases z hz with hn | ⟨-, -, hn⟩ | ⟨-, -, hn⟩
        · have ha := hn (Sum.inl k)
          have hb := hn (Sum.inl 0)
          simp only [pantsIndex, Sum.elim_inl, Fin.succ_zero_eq_one] at ha hb
          simp [Fin.sum_univ_two, pantsIndex, ha, hb]
        all_goals simp [Fin.sum_univ_two, pantsIndex, hn k.succ hs, hn 1 (by decide)]
    · fin_cases k
      · exact absurd rfl hk0
      · refine h.exists_pants_relation hF hp
          (t := ![Sum.inr (Sum.inr ()), Sum.inr (Sum.inl 0), Sum.inl 0]) (c₀ := 0)
          (k := ![1, -1, -1]) ?_ rfl ?_ fun z hz => ?_
        · intro c c' e
          fin_cases c <;> fin_cases c' <;>
            first | rfl | simp [pantsIndex, h.kept_ne, h.kept_ne.symm] at e
        · intro c hc
          fin_cases c <;> first | rfl | exact absurd rfl hc
        · rcases hcases z hz with hn | ⟨ho, hs, hn⟩ | ⟨ho, hs, hn⟩
          · have ha := hn (Sum.inr (Sum.inr ()))
            have hb := hn (Sum.inr (Sum.inl 0))
            have hc := hn (Sum.inl 0)
            simp only [pantsIndex, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
              Fin.succ_zero_eq_one] at ha hb hc
            simp [Fin.sum_univ_three, pantsIndex, ha, hb, hc]
          all_goals
            simp [Fin.sum_univ_three, pantsIndex, hs, hn 1 (by decide), ho 1 (Or.inl rfl)]
      · refine h.exists_pants_relation hF hp (t := ![Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0)])
          (c₀ := 0) (k := ![1, -1]) ?_ rfl ?_ fun z hz => ?_
        · intro c c' e
          fin_cases c <;> fin_cases c' <;> first | rfl | simp [pantsIndex] at e
        · intro c hc
          fin_cases c <;> first | rfl | exact absurd rfl hc
        · rcases hcases z hz with hn | ⟨hn, -⟩ | ⟨hn, -⟩
          · have ha := hn (Sum.inr (Sum.inl 1))
            have hb := hn (Sum.inr (Sum.inl 0))
            simp only [pantsIndex, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
              Matrix.cons_val_one] at ha hb
            simp [Fin.sum_univ_two, pantsIndex, ha, hb]
          all_goals simp [Fin.sum_univ_two, pantsIndex, hn 1 (Or.inl rfl), hn 3 (Or.inr rfl)]
  have hw : ∀ y ∈ range M.w, y ∉ ⋃ a, (F a).union := by
    rintro _ ⟨m, rfl⟩ hm
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact M.w_notMem m a (hFu a ▸ ha)
  obtain ⟨ψ, hψ, hψu⟩ := exists_isPeriodicDomain_of_relations hL (show (0 : Fin 4) ≠ 1 by decide)
    hw (fun y hy => (hφ 0).2.1 y hy) hrel
  rw [hFu, hFu] at hψ
  rw [← hv ψ hψ]
  refine Finset.sum_congr rfl fun x hx => (hψu x hx fun hm => ?_).symm
  obtain ⟨a, ha⟩ := mem_iUnion.1 hm
  rw [hFu] at ha
  rcases eq_or_ne a 0 with rfl | hne
  · exact hu x hx ha
  obtain ⟨c, hc⟩ := mem_iUnion.1 ha
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hne
  obtain ⟨hwin, hband⟩ := hoff x (Or.inr hx)
  by_cases hc' : c = h.kept ∨ c = h.slid
  · obtain ⟨e, he⟩ : ∃ e, pantsIndex h.kept h.slid e = (k.succ, c) := by
      rcases hc' with rfl | rfl
      · exact ⟨Sum.inl k, rfl⟩
      · fin_cases k
        exacts [⟨Sum.inr (Sum.inl 0), rfl⟩, ⟨Sum.inr (Sum.inr ()), rfl⟩,
          ⟨Sum.inr (Sum.inl 1), rfl⟩]
    have := h.range_circle e
    rw [he] at this
    obtain ⟨z, hz, rfl⟩ := this.subset hc
    exact hwin (mem_image_of_mem _ (by have := h.circle_subset e; rw [he] at this; exact this hz))
  · obtain ⟨h1, h2⟩ := not_or.1 hc'
    obtain ⟨θ, rfl⟩ := (h.range_graph ⟨c, h1, h2⟩ k).subset hc
    exact hband _ (mem_image_of_mem _ ⟨mem_univ _,
      by linarith [(abs_lt.1 (h.abs_height ⟨c, h1, h2⟩ k θ)).1],
      by linarith [(abs_lt.1 (h.abs_height ⟨c, h1, h2⟩ k θ)).2]⟩)

end SlideModel

end FloerAnalysis.HS
