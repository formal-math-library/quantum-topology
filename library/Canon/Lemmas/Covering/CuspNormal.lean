/-
An equivariant homeomorphism of a covering space that preserves a cusp is undone near the cusp
by an equivariant homeomorphism covering a homeomorphism of the base isotopic to the identity.
-/
import Canon.Lemmas.Covering.EquivariantOpenChart
import Canon.Lemmas.Jordan.HalfPlanePeriodic
import Canon.Lemmas.Jordan.HalfStripNormal

/-!
# Normalisation near a cusp

Let `p : X → S` be a quotient covering map for a group `G`.  A *cusp chart* is an open
embedding `χ` of the upper half plane into `X` which intertwines the unit translation with an
element `γ` of `G`, such that the elements of `G` carrying a point of the chart into the chart
are the powers of `γ`, and such that the closed horoballs `R ≤ im` have closed images in `S`.
The end `im → +∞` of the chart is the cusp.

Let `Φ` be a homeomorphism of `X` commuting with `G` which maps the horoball `R₀ ≤ im` of the
chart into the chart and keeps the cusp (the height of the image goes to infinity with the
height).  Then `Φ` is undone on all translates of this horoball by a homeomorphism of `X`
commuting with `G`, moving only points of the translates of the chart, which covers a
homeomorphism of `S` isotopic to the identity.

A cusp on the boundary of the surface is treated in the same way, with the half strip
`0 < im`, `0 ≤ re ≤ 1` in place of the half plane and no translation: the chart meets none of
its other translates, and `Φ` is asked to keep the two boundary rays.

## Main results

* `IsQuotientCoveringMap.exists_homeomorph_isotopicB_of_cusp`: the statement above.
* `IsQuotientCoveringMap.exists_homeomorph_isotopicB_of_boundary_cusp`: the same for a cusp on
  the boundary.
-/

open Set Topology

namespace IsQuotientCoveringMap

variable {X S G : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace S]
  {p : X → S}

/-- **Normalisation of an equivariant homeomorphism near a cusp.**  Let `p : X → S` be a
quotient covering map for `G` and `χ` a cusp chart: an open embedding of the upper half plane
with `χ (w + 1) = γ • χ w`, such that only the powers of `γ` carry a point of the chart into
the chart and the closed horoballs `R ≤ im` have closed images in `S`.  Let the homeomorphism
`Φ` of `X` commute with `G`, map the horoball `R₀ ≤ im` into the chart, and keep the cusp.
Then there are a homeomorphism `Ψ` of `X` commuting with `G` and the homeomorphism `ψ` of `S`
that it covers such that `ψ` is isotopic to the identity, `Ψ` fixes the points outside the
translates of the chart, and `Ψ ∘ Φ` is the identity on the translates of the horoball
`R₀ ≤ im`. -/
theorem exists_homeomorph_isotopicB_of_cusp (hp : IsQuotientCoveringMap p G) {γ : G}
    {χ : {w : ℂ // 0 < w.im} → X} (hχ : IsOpenEmbedding χ)
    (hγ : ∀ w w' : {w : ℂ // 0 < w.im}, (w' : ℂ) = w + 1 → χ w' = γ • χ w)
    (hstab : ∀ (g : G) (w w' : {w : ℂ // 0 < w.im}), g • χ w = χ w' → g ∈ Subgroup.zpowers γ)
    (hclosed : ∀ R : ℝ, 0 < R → IsClosed (p '' (χ '' {w | R ≤ (w : ℂ).im})))
    (Φ : X ≃ₜ X) (hΦ : ∀ (g : G) (x : X), Φ (g • x) = g • Φ x) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hΦχ : ∀ w : {w : ℂ // 0 < w.im}, R₀ ≤ (w : ℂ).im → Φ (χ w) ∈ range χ)
    (hprop : ∀ M : ℝ, ∃ R : ℝ, ∀ w w' : {w : ℂ // 0 < w.im}, R ≤ (w : ℂ).im →
      Φ (χ w) = χ w' → M ≤ (w' : ℂ).im) :
    ∃ (Ψ : X ≃ₜ X) (ψ : S ≃ₜ S), (∀ (g : G) (x : X), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∀ x, (∀ g : G, g • x ∉ range χ) → Ψ x = x) ∧
      ∀ (g : G) (w : {w : ℂ // 0 < w.im}), R₀ ≤ (w : ℂ).im → Ψ (Φ (g • χ w)) = g • χ w := by
  classical
  -- integer translations in the chart
  have hshift : ∀ (n : ℤ) (w : {w : ℂ // 0 < w.im}), 0 < ((w : ℂ) + n).im := fun n w => by
    simpa using w.2
  have hγZ : ∀ (n : ℤ) (w w' : {w : ℂ // 0 < w.im}), (w' : ℂ) = w + n →
      χ w' = γ ^ n • χ w := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      intro w w' h
      have e : w' = w := Subtype.ext (by simpa using h)
      rw [e, zpow_zero, one_smul]
    | succ k ih =>
      intro w w' h
      have h1 := ih w ⟨(w : ℂ) + ((k : ℕ) : ℤ), hshift _ w⟩ rfl
      have h2 := hγ ⟨(w : ℂ) + ((k : ℕ) : ℤ), hshift _ w⟩ w' (by
        rw [h]
        push_cast
        ring)
      rw [h2, h1, smul_smul, add_comm ((k : ℕ) : ℤ) 1, zpow_one_add]
    | pred k ih =>
      intro w w' h
      have h1 := ih w ⟨(w : ℂ) + ((-((k : ℕ) : ℤ) : ℤ) : ℂ), hshift _ w⟩ rfl
      have h2 := hγ w' ⟨(w : ℂ) + ((-((k : ℕ) : ℤ) : ℤ) : ℂ), hshift _ w⟩ (by
        rw [h]
        push_cast
        ring)
      rw [h1, ← inv_smul_eq_iff] at h2
      rw [← h2, smul_smul, ← zpow_neg_one, ← zpow_add]
      congr 2
      ring
  -- the local expression of `Φ` on the horoball
  let e := hχ.isEmbedding.toHomeomorph
  let up : {w : ℂ | R₀ ≤ w.im} → {w : ℂ // 0 < w.im} := fun w => ⟨w, hR₀.trans_le w.2⟩
  have hup : Continuous up := continuous_subtype_val.subtype_mk _
  let m₀ : {w : ℂ | R₀ ≤ w.im} → {w : ℂ // 0 < w.im} := fun w =>
    e.symm ⟨Φ (χ (up w)), hΦχ (up w) w.2⟩
  have hm₀c : Continuous m₀ :=
    e.symm.continuous.comp ((Φ.continuous.comp (hχ.continuous.comp hup)).subtype_mk _)
  have hm₀ : ∀ w : {w : ℂ | R₀ ≤ w.im}, χ (m₀ w) = Φ (χ (up w)) := fun w =>
    congrArg Subtype.val (e.apply_symm_apply ⟨Φ (χ (up w)), hΦχ (up w) w.2⟩)
  set m : ℂ → ℂ := fun w => if h : R₀ ≤ w.im then ((m₀ ⟨w, h⟩ : {w : ℂ // 0 < w.im}) : ℂ) else w
    with hm_def
  have hmT : ∀ (w : ℂ) (h : R₀ ≤ w.im), m w = (m₀ ⟨w, h⟩ : {w : ℂ // 0 < w.im}) := fun w h =>
    dif_pos h
  have hm : ∀ (w : ℂ) (h : R₀ ≤ w.im), ∃ hpos : 0 < (m w).im,
      χ ⟨m w, hpos⟩ = Φ (χ ⟨w, hR₀.trans_le h⟩) := by
    intro w h
    have hpos : 0 < (m w).im := by
      rw [hmT w h]
      exact (m₀ ⟨w, h⟩).2
    refine ⟨hpos, ?_⟩
    have e1 : (⟨m w, hpos⟩ : {w : ℂ // 0 < w.im}) = m₀ ⟨w, h⟩ := Subtype.ext (hmT w h)
    rw [e1]
    exact hm₀ ⟨w, h⟩
  have hc : ContinuousOn m {w : ℂ | R₀ ≤ w.im} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e1 : ({w : ℂ | R₀ ≤ w.im}).domRestrict m =
        fun w => ((m₀ w : {w : ℂ // 0 < w.im}) : ℂ) := funext fun w => hmT w w.2
    rw [e1]
    exact continuous_subtype_val.comp hm₀c
  have hinj : InjOn m {w : ℂ | R₀ ≤ w.im} := by
    intro w hw w' hw' hww
    obtain ⟨hpos, h1⟩ := hm w hw
    obtain ⟨hpos', h1'⟩ := hm w' hw'
    have e1 : (⟨m w, hpos⟩ : {w : ℂ // 0 < w.im}) = ⟨m w', hpos'⟩ := Subtype.ext hww
    rw [e1, h1'] at h1
    exact congrArg Subtype.val (hχ.injective (Φ.injective h1)).symm
  have hper : ∀ w : ℂ, R₀ ≤ w.im → m (w + 1) = m w + 1 := by
    intro w hw
    have hw1 : R₀ ≤ (w + 1).im := by simpa using hw
    obtain ⟨hpos, h1⟩ := hm w hw
    obtain ⟨hpos', h1'⟩ := hm (w + 1) hw1
    have hpos1 : 0 < (m w + 1).im := by simpa using hpos
    have h3 : χ ⟨m w + 1, hpos1⟩ = γ • χ ⟨m w, hpos⟩ := hγ _ _ rfl
    have h4 : χ ⟨w + 1, hR₀.trans_le hw1⟩ = γ • χ ⟨w, hR₀.trans_le hw⟩ := hγ _ _ rfl
    rw [h4, hΦ, ← h1, ← h3] at h1'
    exact congrArg Subtype.val (hχ.injective h1')
  have hpos : ∀ w : ℂ, R₀ ≤ w.im → 0 < (m w).im := fun w hw => (hm w hw).1
  have hprop' : ∀ M : ℝ, ∃ R : ℝ, ∀ w : ℂ, R₀ ≤ w.im → R ≤ w.im → M ≤ (m w).im := by
    intro M
    obtain ⟨R, hR⟩ := hprop M
    refine ⟨R, fun w hw hRw => ?_⟩
    obtain ⟨hpos, h1⟩ := hm w hw
    exact hR ⟨w, hR₀.trans_le hw⟩ ⟨m w, hpos⟩ hRw h1.symm
  -- the isotopy of the half plane
  obtain ⟨ε, F, hε, hF0, hFh, hFε, hFper, hFm⟩ :=
    Jordan.exists_isotopy_halfPlane_of_periodic hR₀ hc hinj hper hpos hprop'
  have hFpos : ∀ (t : unitInterval) (w : ℂ), 0 < w.im ↔ 0 < (F (t, w)).im := by
    intro t w
    constructor
    · intro hw
      by_contra hcon
      rw [not_lt] at hcon
      have h1 := hFε t _ (hcon.trans hε.le)
      have h3 : F (t, w) = w := (hFh t).injective h1
      rw [h3] at hcon
      exact absurd hw (not_lt.2 hcon)
    · intro hw
      by_contra hcon
      rw [not_lt] at hcon
      rw [hFε t w (hcon.trans hε.le)] at hw
      exact absurd hw (not_lt.2 hcon)
  let F' : C(unitInterval × {w : ℂ // 0 < w.im}, {w : ℂ // 0 < w.im}) :=
    ⟨fun q => ⟨F (q.1, q.2), (hFpos q.1 q.2).1 q.2.2⟩,
      (F.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hF'val : ∀ t d, ((F' (t, d) : {w : ℂ // 0 < w.im}) : ℂ) = F (t, d) := fun t d => rfl
  have hF'h : ∀ t, IsHomeomorph fun d => F' (t, d) := fun t =>
    ((hFh t).homeomorph.subtype (hFpos t)).isHomeomorph
  have hF'W : ∀ t, ∀ d ∉ {d : {w : ℂ // 0 < w.im} | ε ≤ (d : ℂ).im}, F' (t, d) = d := by
    intro t d hd
    exact Subtype.ext (hFε t d (not_le.1 hd).le)
  have hF'0 : ∀ d, F' (0, d) = d := fun d => Subtype.ext (hF0 d)
  have hFperZ : ∀ (t : unitInterval) (n : ℤ) (w : ℂ), F (t, w + n) = F (t, w) + n :=
    fun t n w => (Jordan.apply_add_intCast_of_apply_add_one (f := fun w => F (t, w))
      (T := univ) (fun _ => Iff.rfl) (fun w _ => hFper t w) n w (mem_univ w)).2
  have hstab' : ∀ (g : G) (d d' : {w : ℂ // 0 < w.im}), g • χ d = χ d' →
      ∀ e : {w : ℂ // 0 < w.im}, g • χ e ∈ range χ := by
    intro g d d' h e
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hstab g d d' h)
    exact ⟨⟨(e : ℂ) + n, hshift n e⟩, hγZ n e _ rfl⟩
  have hF'G : ∀ (t : unitInterval) (g : G) (d d' : {w : ℂ // 0 < w.im}), g • χ d = χ d' →
      g • χ (F' (t, d)) = χ (F' (t, d')) := by
    intro t g d d' h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hstab g d d' h)
    rw [← hγZ n d ⟨(d : ℂ) + n, hshift n d⟩ rfl] at h
    have hd' : (d' : ℂ) = d + n := congrArg Subtype.val (hχ.injective h).symm
    refine (hγZ n _ _ ?_).symm
    rw [hF'val, hF'val, hd', hFperZ]
  have hW : IsClosed (⋃ g : G, (g • ·) '' (χ '' {d : {w : ℂ // 0 < w.im} | ε ≤ (d : ℂ).im})) := by
    have e1 : (⋃ g : G, (g • ·) '' (χ '' {d : {w : ℂ // 0 < w.im} | ε ≤ (d : ℂ).im})) =
        p ⁻¹' (p '' (χ '' {d : {w : ℂ // 0 < w.im} | ε ≤ (d : ℂ).im})) := by
      ext x
      simp only [mem_iUnion, mem_image, mem_preimage]
      constructor
      · rintro ⟨g, y, hy, rfl⟩
        exact ⟨y, hy, (hp.map_smul g).symm⟩
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hyx.symm
        exact ⟨g, y, hy, hg⟩
    rw [e1]
    exact (hclosed ε hε).preimage hp.continuous
  obtain ⟨Ψ, ψ, hΨG, hψ, hΨχ, hΨoff, hiso⟩ :=
    hp.exists_homeomorph_isotopicB_of_open_chart hχ hstab' hW F' hF'h hF'W hF'G hF'0
  refine ⟨Ψ, ψ, hΨG, hψ, hiso, fun x hx => hΨoff x fun g d h => hx g⁻¹ ⟨d, by
    rw [← h, inv_smul_smul]⟩, fun g w hw => ?_⟩
  obtain ⟨hpos, h1⟩ := hm w hw
  rw [hΦ, ← h1, hΨχ]
  congr 2
  exact Subtype.ext (hFm w hw)

/-- **Normalisation of an equivariant homeomorphism near a cusp on the boundary.**  Let
`p : X → S` be a quotient covering map for `G` and `χ` an open embedding of the half strip
`0 < im`, `0 ≤ re ≤ 1` into `X` such that no element of `G` other than `1` carries a point of
the chart into the chart and the closed horoballs `R ≤ im` have closed images in `S`.  Let the
homeomorphism `Φ` of `X` commute with `G`, map the horoball `R₀ ≤ im` into the chart, keeping
the cusp and each of the two boundary rays `re = 0` and `re = 1`.  Then there are a
homeomorphism `Ψ` of `X` commuting with `G` and the homeomorphism `ψ` of `S` that it covers
such that `ψ` is isotopic to the identity, `Ψ` fixes the points outside the translates of the
chart, and `Ψ ∘ Φ` is the identity on the translates of the horoball `R₀ ≤ im`. -/
theorem exists_homeomorph_isotopicB_of_boundary_cusp (hp : IsQuotientCoveringMap p G)
    {χ : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} → X} (hχ : IsOpenEmbedding χ)
    (hstab : ∀ (g : G) (w w' : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}),
      g • χ w = χ w' → g = 1)
    (hclosed : ∀ R : ℝ, 0 < R → IsClosed (p '' (χ '' {w | R ≤ (w : ℂ).im})))
    (Φ : X ≃ₜ X) (hΦ : ∀ (g : G) (x : X), Φ (g • x) = g • Φ x) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hΦχ : ∀ w : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}, R₀ ≤ (w : ℂ).im →
      Φ (χ w) ∈ range χ)
    (hprop : ∀ M : ℝ, ∃ R : ℝ, ∀ w w' : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1},
      R ≤ (w : ℂ).im → Φ (χ w) = χ w' → M ≤ (w' : ℂ).im)
    (hbd : ∀ w w' : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}, R₀ ≤ (w : ℂ).im →
      Φ (χ w) = χ w' →
        ((w' : ℂ).re = 0 ↔ (w : ℂ).re = 0) ∧ ((w' : ℂ).re = 1 ↔ (w : ℂ).re = 1)) :
    ∃ (Ψ : X ≃ₜ X) (ψ : S ≃ₜ S), (∀ (g : G) (x : X), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∀ x, (∀ g : G, g • x ∉ range χ) → Ψ x = x) ∧
      ∀ (g : G) (w : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}), R₀ ≤ (w : ℂ).im →
        Ψ (Φ (g • χ w)) = g • χ w := by
  classical
  -- the local expression of `Φ` on the horoball
  let e := hχ.isEmbedding.toHomeomorph
  let up : {w : ℂ | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} →
      {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} := fun w =>
    ⟨w, hR₀.trans_le w.2.1, w.2.2.1, w.2.2.2⟩
  have hup : Continuous up := continuous_subtype_val.subtype_mk _
  let m₀ : {w : ℂ | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} →
      {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} := fun w =>
    e.symm ⟨Φ (χ (up w)), hΦχ (up w) w.2.1⟩
  have hm₀c : Continuous m₀ :=
    e.symm.continuous.comp ((Φ.continuous.comp (hχ.continuous.comp hup)).subtype_mk _)
  have hm₀ : ∀ w : {w : ℂ | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}, χ (m₀ w) = Φ (χ (up w)) :=
    fun w => congrArg Subtype.val (e.apply_symm_apply ⟨Φ (χ (up w)), hΦχ (up w) w.2.1⟩)
  set m : ℂ → ℂ := fun w =>
    if h : R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1 then
      ((m₀ ⟨w, h⟩ : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}) : ℂ) else w with hm_def
  have hmT : ∀ (w : ℂ) (h : R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1),
      m w = (m₀ ⟨w, h⟩ : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}) := fun w h => dif_pos h
  have hm : ∀ (w : ℂ) (h : R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1),
      ∃ hD : 0 < (m w).im ∧ 0 ≤ (m w).re ∧ (m w).re ≤ 1,
        χ ⟨m w, hD⟩ = Φ (χ ⟨w, hR₀.trans_le h.1, h.2.1, h.2.2⟩) := by
    intro w h
    have hD : 0 < (m w).im ∧ 0 ≤ (m w).re ∧ (m w).re ≤ 1 := by
      rw [hmT w h]
      exact (m₀ ⟨w, h⟩).2
    refine ⟨hD, ?_⟩
    have e1 : (⟨m w, hD⟩ : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}) = m₀ ⟨w, h⟩ :=
      Subtype.ext (hmT w h)
    rw [e1]
    exact hm₀ ⟨w, h⟩
  have hc : ContinuousOn m {w : ℂ | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e1 : ({w : ℂ | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}).domRestrict m =
        fun w => ((m₀ w : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}) : ℂ) :=
      funext fun w => hmT w w.2
    rw [e1]
    exact continuous_subtype_val.comp hm₀c
  have hinj : InjOn m {w : ℂ | R₀ ≤ w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} := by
    intro w hw w' hw' hww
    obtain ⟨hD, h1⟩ := hm w hw
    obtain ⟨hD', h1'⟩ := hm w' hw'
    have e1 : (⟨m w, hD⟩ : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}) = ⟨m w', hD'⟩ :=
      Subtype.ext hww
    rw [e1, h1'] at h1
    exact congrArg Subtype.val (hχ.injective (Φ.injective h1)).symm
  have hpos : ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 →
      0 < (m w).im ∧ 0 ≤ (m w).re ∧ (m w).re ≤ 1 := fun w h1 h2 h3 => (hm w ⟨h1, h2, h3⟩).1
  have hbd' : ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 →
      ((m w).re = 0 ↔ w.re = 0) ∧ ((m w).re = 1 ↔ w.re = 1) := by
    intro w h1 h2 h3
    obtain ⟨hD, h4⟩ := hm w ⟨h1, h2, h3⟩
    exact hbd ⟨w, hR₀.trans_le h1, h2, h3⟩ ⟨m w, hD⟩ h1 h4.symm
  have hprop' : ∀ M : ℝ, ∃ R : ℝ, ∀ w : ℂ, R₀ ≤ w.im → 0 ≤ w.re → w.re ≤ 1 → R ≤ w.im →
      M ≤ (m w).im := by
    intro M
    obtain ⟨R, hR⟩ := hprop M
    refine ⟨R, fun w h1 h2 h3 hRw => ?_⟩
    obtain ⟨hD, h4⟩ := hm w ⟨h1, h2, h3⟩
    exact hR ⟨w, hR₀.trans_le h1, h2, h3⟩ ⟨m w, hD⟩ hRw h4.symm
  -- the isotopy of the half strip
  obtain ⟨ε, F, hε, hF0, hFh, hFε, hFP, hFm⟩ :=
    Jordan.exists_isotopy_halfStrip hR₀ hc hinj hpos hbd' hprop'
  have hFpos : ∀ (t : unitInterval) (w : ℂ), 0 < w.im ↔ 0 < (F (t, w)).im := by
    intro t w
    constructor
    · intro hw
      by_contra hcon
      rw [not_lt] at hcon
      have h1 := hFε t _ (hcon.trans hε.le)
      have h3 : F (t, w) = w := (hFh t).injective h1
      rw [h3] at hcon
      exact absurd hw (not_lt.2 hcon)
    · intro hw
      by_contra hcon
      rw [not_lt] at hcon
      rw [hFε t w (hcon.trans hε.le)] at hw
      exact absurd hw (not_lt.2 hcon)
  have hFD : ∀ (t : unitInterval) (w : ℂ), (0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1) ↔
      (0 < (F (t, w)).im ∧ 0 ≤ (F (t, w)).re ∧ (F (t, w)).re ≤ 1) := fun t w =>
    and_congr (hFpos t w) (hFP t w).symm
  let F' : C(unitInterval × {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1},
      {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}) :=
    ⟨fun q => ⟨F (q.1, q.2), (hFD q.1 q.2).1 q.2.2⟩,
      (F.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hF'h : ∀ t, IsHomeomorph fun d => F' (t, d) := fun t =>
    ((hFh t).homeomorph.subtype (hFD t)).isHomeomorph
  have hF'W : ∀ t, ∀ d ∉ {d : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} | ε ≤ (d : ℂ).im},
      F' (t, d) = d := by
    intro t d hd
    exact Subtype.ext (hFε t d (not_le.1 hd).le)
  have hF'0 : ∀ d, F' (0, d) = d := fun d => Subtype.ext (hF0 d)
  have hstab' : ∀ (g : G) (d d' : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}), g • χ d = χ d' →
      ∀ e : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}, g • χ e ∈ range χ := by
    intro g d d' h e
    rw [hstab g d d' h, one_smul]
    exact mem_range_self e
  have hF'G : ∀ (t : unitInterval) (g : G) (d d' : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1}),
      g • χ d = χ d' → g • χ (F' (t, d)) = χ (F' (t, d')) := by
    intro t g d d' h
    have hg := hstab g d d' h
    rw [hg, one_smul] at h
    rw [hg, one_smul, hχ.injective h]
  have hW : IsClosed (⋃ g : G, (g • ·) ''
      (χ '' {d : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} | ε ≤ (d : ℂ).im})) := by
    have e1 : (⋃ g : G, (g • ·) ''
        (χ '' {d : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} | ε ≤ (d : ℂ).im})) =
        p ⁻¹' (p '' (χ '' {d : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} | ε ≤ (d : ℂ).im})) := by
      ext x
      simp only [mem_iUnion, mem_image, mem_preimage]
      constructor
      · rintro ⟨g, y, hy, rfl⟩
        exact ⟨y, hy, (hp.map_smul g).symm⟩
      · rintro ⟨y, hy, hyx⟩
        obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hyx.symm
        exact ⟨g, y, hy, hg⟩
    rw [e1]
    exact (hclosed ε hε).preimage hp.continuous
  obtain ⟨Ψ, ψ, hΨG, hψ, hΨχ, hΨoff, hiso⟩ :=
    hp.exists_homeomorph_isotopicB_of_open_chart hχ hstab' hW F' hF'h hF'W hF'G hF'0
  refine ⟨Ψ, ψ, hΨG, hψ, hiso, fun x hx => hΨoff x fun g d h => hx g⁻¹ ⟨d, by
    rw [← h, inv_smul_smul]⟩, fun g w hw => ?_⟩
  obtain ⟨hD, h1⟩ := hm w ⟨hw, w.2.2.1, w.2.2.2⟩
  rw [hΦ, ← h1, hΨχ]
  congr 2
  exact Subtype.ext (hFm w hw w.2.2.1 w.2.2.2)

end IsQuotientCoveringMap
