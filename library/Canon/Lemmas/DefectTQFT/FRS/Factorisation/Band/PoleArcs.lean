/-
The boundary of the half-discs of a cut sheet in a layout.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.EndArcs

/-!
# The ends of the segments at the poles

The circle of a half-disc with its margin is two arcs, one from each side of the margin up to the
pole.  Where a layout has only the boundary in the half-discs and a piece with slots on the
boundary at each pole, one ray of the pole runs down each arc, and one segment goes on from its
slot to the margin.  No other segment meets the half-discs with their margins.

## Main definitions

* `DefectTQFT.FRS.IntervalCut.poleArc Y upper right ψ`: the point of the circle at the angle `ψ`
  above the side `right` of the diameter.

## Main results

* `DefectTQFT.FRS.Layout.exists_poleEnds`: the rays and the segments along the arcs.
-/

open CategoryTheory MonoidalCategory Set Filter
open RibbonGraphB (level)
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

theorem side_mul_endPolar_snd (upper right : Bool) (ψ : ℝ) :
    side upper * (endPolar right 1 (side upper * ψ)).2 = Real.sin ψ := by
  cases upper <;> simp [endPolar, side]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

section

variable {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}
  {U U' : C} {ψ₁ : boundaryFields k M N U} {ψ₂ : boundaryFields k N M U'}

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ₁ ψ₂) {c₀ : ℝ}

/-- The point of the circle of the half-disc of side `upper` at the angle `ψ`, measured towards
the pole, above the side `right` of the diameter. -/
def poleArc (upper right : Bool) (ψ : ℝ) : Y.sheet.carrier :=
  Y.cap upper (endPolar right 1 (side upper * ψ))

theorem neg_le_sin {ψ : ℝ} (hc : c₀ ∈ Ioo (0 : ℝ) 1)
    (hψ : ψ ∈ Icc (-Real.arcsin c₀) (π / 2)) : -c₀ ≤ Real.sin ψ := by
  rw [← Real.sin_arcsin (by linarith [hc.1]) hc.2.le, ← Real.sin_neg]
  refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ hψ.2 hψ.1
  linarith [Real.arcsin_le_pi_div_two c₀]

variable (hc : c₀ ∈ Ioo 0 ε) (hε : ε < 1)

include hc hε in
theorem endPolar_mem_discCap (upper right : Bool) {ψ : ℝ}
    (hψ : ψ ∈ Icc (-Real.arcsin c₀) (π / 2)) :
    endPolar right 1 (side upper * ψ) ∈ discCap ε upper :=
  ⟨endPolar_mem_disc right _ ⟨zero_le_one, le_rfl⟩, by
    rw [side_mul_endPolar_snd]
    linarith [neg_le_sin ⟨hc.1, hc.2.trans hε⟩ hψ, hc.2]⟩

include hc hε in
theorem poleArc_mem_boundary (upper right : Bool) {ψ : ℝ}
    (hψ : ψ ∈ Icc (-Real.arcsin c₀) (π / 2)) :
    Y.poleArc upper right ψ ∈ (𝓡∂ 2).boundary Y.sheet.carrier :=
  ((Y.cap_positive upper _ (endPolar_mem_discCap hc hε upper right hψ)).1).2
    (endPolar_one_sq _ _)

include hc hε in
theorem continuousOn_poleArc (upper right : Bool) :
    ContinuousOn (Y.poleArc upper right) (Icc (-Real.arcsin c₀) (π / 2)) :=
  (Y.cap_smooth upper).continuousOn.comp
    (Continuous.continuousOn (by unfold endPolar; fun_prop))
    fun _ hψ => endPolar_mem_discCap hc hε upper right hψ

include hc hε in
/-- The arcs meet only at their poles. -/
theorem poleArc_injective {upper upper' right right' : Bool} {ψ ψ' : ℝ}
    (hψ : ψ ∈ Icc (-Real.arcsin c₀) (π / 2)) (hψ' : ψ' ∈ Icc (-Real.arcsin c₀) (π / 2))
    (h : Y.poleArc upper right ψ = Y.poleArc upper' right' ψ') :
    upper = upper' ∧ ψ = ψ' ∧ (ψ < π / 2 → right = right') := by
  obtain ⟨rfl, he⟩ := Y.cap_injective _ _ _ _ (endPolar_mem_discCap hc hε upper right hψ)
    (endPolar_mem_discCap hc hε upper' right' hψ') h
  have hlo : -(π / 2) ≤ -Real.arcsin c₀ := neg_le_neg (Real.arcsin_le_pi_div_two c₀)
  obtain rfl : ψ = ψ' := Real.injOn_sin ⟨hlo.trans hψ.1, hψ.2⟩ ⟨hlo.trans hψ'.1, hψ'.2⟩ (by
    rw [← side_mul_endPolar_snd upper right, ← side_mul_endPolar_snd upper right', he])
  refine ⟨rfl, rfl, fun hlt => ?_⟩
  have hlo' : -(π / 2) < ψ := by
    have h1 : Real.arcsin c₀ < π / 2 := Real.arcsin_lt_pi_div_two.2 (hc.2.trans hε)
    linarith [hψ.1]
  have hcos := Real.cos_pos_of_mem_Ioo ⟨hlo', hlt⟩
  have h1 := congrArg Prod.fst he
  revert h1
  cases upper <;> cases right <;> cases right' <;> simp [endPolar, side] <;> linarith

/-- At the angle `π / 2` the arcs reach the insertion at the pole. -/
theorem poleArc_pole (upper right : Bool) : Y.poleArc upper right (π / 2) =
    Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr upper)) := by
  rw [(Y.bdry_new upper).1, poleArc]
  congr 1
  cases upper <;> cases right <;> simp [endPolar, side]

include hc in
/-- The points of the circle of a half-disc with a margin are on the arcs. -/
theorem exists_eq_poleArc {upper : Bool} {y : Y.sheet.carrier} {d : ℝ} (hd : d ∈ Icc 0 c₀)
    (hy : y ∈ Y.capRegion d upper) (hyb : y ∈ (𝓡∂ 2).boundary Y.sheet.carrier) :
    ∃ right, ∃ ψ ∈ Icc (-Real.arcsin d) (π / 2), y = Y.poleArc upper right ψ := by
  obtain ⟨p, ⟨hp, hpd⟩, rfl⟩ := hy
  have hsq := ((Y.cap_positive upper p ⟨hp, by linarith [hd.2, hc.2]⟩).1).1 hyb
  refine ⟨decide (0 ≤ p.1), Real.arcsin (side upper * p.2),
    ⟨by rw [← Real.arcsin_neg]; exact Real.monotone_arcsin hpd, Real.arcsin_le_pi_div_two _⟩,
    congrArg (Y.cap upper) ((eq_endPolar_arcsin hsq).trans (congrArg (endPolar _ 1) ?_))⟩
  cases upper <;> simp [side, Real.arcsin_neg]

include hc hε in
theorem poleArc_mem_capRegion (upper right : Bool) {ψ : ℝ}
    (hψ : ψ ∈ Icc (-Real.arcsin c₀) (π / 2)) : Y.poleArc upper right ψ ∈ Y.capRegion c₀ upper :=
  mem_image_of_mem _ ⟨endPolar_mem_disc right _ ⟨zero_le_one, le_rfl⟩, by
    rw [side_mul_endPolar_snd]
    exact neg_le_sin ⟨hc.1, hc.2.trans hε⟩ hψ⟩

include hc in
/-- Below the diameter the arcs come from the arcs at the ends of the interval. -/
theorem rest_endArc (hf : IsIntervalCollar X f ε M N) (upper right : Bool) {ψ : ℝ}
    (hψ : ψ ∈ Ico (-Real.arcsin c₀) 0) :
    f (endPolar right 1 (side upper * ψ)) ∉ f '' chord ∧
      Y.rest (f (endPolar right 1 (side upper * ψ))) = Y.poleArc upper right ψ := by
  have hε' := hf.width.2
  have hψ' : ψ ∈ Icc (-Real.arcsin c₀) (π / 2) := ⟨hψ.1, hψ.2.le.trans (by positivity)⟩
  have hcap := endPolar_mem_discCap hc hε' upper right hψ'
  have hneg : Real.sin ψ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hψ.2
    (by linarith [hψ.1, Real.arcsin_le_pi_div_two c₀, Real.pi_pos])
  have hstrip : endPolar right 1 (side upper * ψ) ∈ discStrip ε := by
    refine ⟨endPolar_mem_disc right _ ⟨zero_le_one, le_rfl⟩, ?_⟩
    have h := side_mul_endPolar_snd upper right ψ
    have h' := neg_le_sin ⟨hc.1, hc.2.trans hε'⟩ hψ'
    rw [abs_lt]
    cases upper <;> simp [side] at h ⊢ <;> constructor <;> linarith [hc.2]
  have hoff : f (endPolar right 1 (side upper * ψ)) ∉ f '' chord := by
    rintro ⟨q, hq, he⟩
    have hqs : q ∈ discStrip ε := ⟨hq.1, by rw [hq.2, abs_zero]; exact hf.width.1⟩
    have h := side_mul_endPolar_snd upper right ψ
    rw [← hf.injOn hqs hstrip he, hq.2, mul_zero] at h
    exact hneg.ne h.symm
  exact ⟨hoff, (Y.overlap _ hoff upper _ hcap).2 ⟨by rwa [side_mul_endPolar_snd], rfl⟩⟩

end IntervalCut

end

variable [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ₁ : boundaryFields k M N U}
  {ψ₂ : boundaryFields k N M U'} {Y : IntervalCut X f ε M N U U' ψ₁ ψ₂}
  {cY : BoundaryCollar Y.sheet.carrier}

omit [RightRigidCategory C] in
/-- **The ends of the segments at the poles.**  On each arc of a half-disc one ray of the pole
runs from the pole down to the angle `low`, one segment from there to the margin, and no other
segment meets the arc. -/
theorem Layout.exists_poleEnds (L : Layout cY) {site : Bool → L.Site} {c₀ : ℝ}
    (hc : c₀ ∈ Ioo 0 ε) (hε : ε < 1)
    (hpoint : ∀ u, L.point (site u) = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr u)))
    (hregion : ∀ u, L.region (site u) = Y.capRegion c₀ u)
    (hdisc : ∀ u, (L.disc (site u)).carrier ⊆ Y.capRegion 0 u)
    (hapart : ∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i'))
    (hcap : ∀ u, L.carrier ∩ Y.capRegion c₀ u ⊆ (𝓡∂ 2).boundary Y.sheet.carrier) :
    ∃ (ray : ∀ u : Bool, Bool → Fin (L.size (site u))) (low : Bool → Bool → ℝ)
      (time : Bool → Bool → ℝ → ℝ), (∀ u, Function.Bijective (ray u)) ∧
      ∀ u right, low u right ∈ Ico 0 (π / 2) ∧
        ContinuousOn (time u right) (Icc (-Real.arcsin c₀) (low u right)) ∧
        InjOn (time u right) (Icc (-Real.arcsin c₀) (low u right)) ∧
        time u right (low u right) = level (L.rayEnd (site u) (ray u right)).2 ∧
        (∀ ψ ∈ Icc (-Real.arcsin c₀) (low u right), time u right ψ ∈ Icc (0 : ℝ) 1 ∧
          L.curve (L.rayEnd (site u) (ray u right)).1 (time u right ψ) =
            Y.poleArc u right ψ) ∧
        ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ψ ∈ Ico (-Real.arcsin c₀) (π / 2),
          L.curve σ s = Y.poleArc u right ψ → σ = (L.rayEnd (site u) (ray u right)).1 ∧
            ψ ≤ low u right ∧ s = time u right ψ := by
  classical
  set lo := -Real.arcsin c₀ with hlo
  have hlo0 : lo < 0 := neg_neg_of_pos (Real.arcsin_pos.2 hc.1)
  have hc01 : c₀ ∈ Icc 0 c₀ := ⟨hc.1.le, le_rfl⟩
  have hhalf : Icc 0 (π / 2) ⊆ Icc lo (π / 2) := Icc_subset_Icc_left hlo0.le
  have hsub0 : ∀ u, Y.capRegion 0 u ⊆ Y.capRegion c₀ u := fun u =>
    image_mono fun p hp => ⟨hp.1, by linarith [hp.2, hc.1]⟩
  -- the rays of the poles run along the arcs
  have hray : ∀ u (j : Fin (L.size (site u))), ∃ right, ∃ h : ℝ → ℝ,
      ContinuousOn h (Icc 0 ((L.piece (site u)).a j)) ∧
      InjOn h (Icc 0 ((L.piece (site u)).a j)) ∧ h 0 = π / 2 ∧
      ∀ ρ ∈ Icc 0 ((L.piece (site u)).a j), h ρ ∈ Icc 0 (π / 2) ∧
        Y.poleArc u right (h ρ) = (L.disc (site u)).rayCurve (L.angle (site u)) j ρ := by
    intro u j
    set W := L.disc (site u) with hW
    set γ := W.rayCurve (L.angle (site u)) j with hγ
    have hstar := L.star (site u)
    have ha := (L.piece (site u)).a_mem j
    have hsubR : Icc 0 ((L.piece (site u)).a j) ⊆ Icc 0 W.radius := Icc_subset_Icc_right ha.2.le
    have hcentre : γ 0 = Y.poleArc u true (π / 2) := by
      rw [Y.poleArc_pole, ← hpoint, ← L.centre]
      simp [hγ, hW, Net.Disc.rayCurve, Net.polar, Net.Disc.centrePt]
    have hinj : InjOn γ (Icc 0 ((L.piece (site u)).a j)) := fun x hx y hy e => by
      rcases hx.1.eq_or_lt with rfl | hx0
      · rcases hy.1.eq_or_lt with rfl | hy0
        · rfl
        · exact (hstar.rayCurve_injective ⟨hy0, (hsubR hy).2⟩ (hsubR hx) e.symm).2.symm
      · exact (hstar.rayCurve_injective ⟨hx0, (hsubR hx).2⟩ (hsubR hy) e).2
    obtain ⟨right, h, hh, hhi, hspec⟩ := exists_lift_of_cover (μ := γ)
      (g := fun s => Y.poleArc u s) (p := fun _ : Bool => 0) (q := fun _ => π / 2) ha.1
      ((hstar.continuousOn_rayCurve j).mono hsubR) hinj
      (fun s => (Y.continuousOn_poleArc hc hε u s).mono hhalf)
      (fun s x hx y hy e => (Y.poleArc_injective hc hε (hhalf hx) (hhalf hy) e).2.1)
      (fun ρ hρ => by
        obtain ⟨hG, hd⟩ := hstar.rayCurve_mem (j := j) (hsubR (Ioo_subset_Icc_self hρ))
        obtain ⟨s, x, hx, e⟩ := Y.exists_eq_poleArc hc (left_mem_Icc.2 hc.1.le) (hdisc u hd)
          (hcap u ⟨hG, hsub0 u (hdisc u hd)⟩)
        rw [Real.arcsin_zero, neg_zero] at hx
        exact ⟨s, x, hx, e.symm⟩)
      (fun ρ hρ s s' ⟨x, hx, e⟩ ⟨x', hx', e'⟩ => by
        obtain ⟨-, -, h⟩ := Y.poleArc_injective hc hε (hhalf hx) (hhalf hx') (e.trans e'.symm)
        refine h (hx.2.lt_of_ne fun hxe => ?_)
        subst hxe
        exact hstar.rayCurve_ne_centrePt ⟨hρ.1, hρ.2.le.trans ha.2.le⟩
          ((e.symm.trans (Y.poleArc_pole u s)).trans ((hpoint u).symm.trans (L.centre _).symm)))
    have h0 := hspec 0 (left_mem_Icc.2 ha.1.le)
    exact ⟨right, h, hh, hhi, (Y.poleArc_injective hc hε (hhalf h0.1)
      (hhalf (right_mem_Icc.2 (by positivity))) (h0.2.trans hcentre)).2.1, hspec⟩
  choose sideOf lift hlc hli hl0 hlspec using hray
  set bot : ∀ u, Fin (L.size (site u)) → ℝ := fun u j => lift u j ((L.piece (site u)).a j)
    with hbot
  have hbot_mem : ∀ u j, bot u j ∈ Ico 0 (π / 2) := fun u j => by
    have ha := (L.piece (site u)).a_mem j
    obtain ⟨h1, h2⟩ := (hlspec u j _ (right_mem_Icc.2 ha.1.le)).1
    exact ⟨h1, h2.lt_of_ne fun e =>
      ha.1.ne' (hli u j (right_mem_Icc.2 ha.1.le) (left_mem_Icc.2 ha.1.le)
        (e.trans (hl0 u j).symm))⟩
  -- a point of an arc on a ray
  have honray : ∀ u j, ∀ ψ ∈ Icc (bot u j) (π / 2), ∃ ρ ∈ Icc 0 ((L.piece (site u)).a j),
      lift u j ρ = ψ ∧ (L.disc (site u)).rayCurve (L.angle _) j ρ = Y.poleArc u (sideOf u j) ψ :=
    fun u j ψ hψ => by
    have ha := (L.piece (site u)).a_mem j
    have hmem : ψ ∈ lift u j '' Icc 0 ((L.piece (site u)).a j) := by
      rw [image_Icc_eq_uIcc ha.1.le (hlc u j) (hli u j), hl0 u j,
        uIcc_of_ge (hbot_mem u j).2.le]
      exact hψ
    obtain ⟨ρ, hρ, rfl⟩ := hmem
    exact ⟨ρ, hρ, rfl, (hlspec u j ρ hρ).2.symm⟩
  -- a point of a ray on an arc
  have hofray : ∀ u j ρ, ρ ∈ Ioc 0 ((L.piece (site u)).a j) → ∀ right, ∀ ψ ∈ Ico lo (π / 2),
      (L.disc (site u)).rayCurve (L.angle _) j ρ = Y.poleArc u right ψ →
      right = sideOf u j ∧ bot u j ≤ ψ ∧ lift u j ρ = ψ := fun u j ρ hρ right ψ hψ e => by
    have hρ' := Ioc_subset_Icc_self hρ
    have ha := (L.piece (site u)).a_mem j
    obtain ⟨-, he, hr⟩ := Y.poleArc_injective hc hε (Ico_subset_Icc_self hψ)
      (hhalf (hlspec u j ρ hρ').1) (e.symm.trans (hlspec u j ρ hρ').2.symm)
    refine ⟨hr hψ.2, ?_, he.symm⟩
    have hm : lift u j ρ ∈ lift u j '' Icc 0 ((L.piece (site u)).a j) := mem_image_of_mem _ hρ'
    rw [image_Icc_eq_uIcc ha.1.le (hlc u j) (hli u j), hl0 u j,
      uIcc_of_ge (hbot_mem u j).2.le] at hm
    exact hm.1.trans_eq he.symm
  -- what is at a point of an arc
  have hat : ∀ u right, ∀ ψ ∈ Ico lo (π / 2),
      (∃ j, sideOf u j = right ∧ bot u j ≤ ψ) ∨
        ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, L.curve σ s = Y.poleArc u right ψ := by
    intro u right ψ hψ
    set y := Y.poleArc u right ψ with hy
    have hreg : y ∈ L.region (site u) :=
      (hregion u).symm ▸ Y.poleArc_mem_capRegion hc hε u right (Ico_subset_Icc_self hψ)
    rcases L.cuts.cover y (L.boundary_subset
      (Y.poleArc_mem_boundary hc hε u right (Ico_subset_Icc_self hψ))) with
      ⟨i, hi⟩ | ⟨i, j, ρ, hρ, hi⟩ | h
    · by_cases h : i = site u
      · subst h
        rw [L.centre, hpoint, ← Y.poleArc_pole u right] at hi
        exact absurd (Y.poleArc_injective hc hε (Ico_subset_Icc_self hψ)
          (hhalf (right_mem_Icc.2 (by positivity))) hi).2.1 hψ.2.ne
      · exact absurd hreg (disjoint_left.1 (hapart i _ h)
          (hi ▸ (L.disc i).openPart_subset_carrier (L.disc i).centrePt_mem_openPart))
    · have hρR : ρ ∈ Icc 0 (L.disc i).radius :=
        ⟨hρ.1.le, hρ.2.le.trans ((L.piece i).a_mem j).2.le⟩
      by_cases h : i = site u
      · subst h
        obtain ⟨h1, h2, -⟩ := hofray u j ρ (Ioo_subset_Ioc_self hρ) right ψ hψ hi.symm
        exact .inl ⟨j, h1.symm, h2⟩
      · exact absurd hreg (disjoint_left.1 (hapart i _ h)
          (hi ▸ ((L.star i).rayCurve_mem hρR).2))
    · exact .inr h
  have hbij : ∀ u, Function.Bijective (sideOf u) := by
    refine fun u => ⟨fun j j' e => ?_, fun right => ?_⟩
    · obtain ⟨ψ, hψ, hψ'⟩ := exists_between
        (max_lt (hbot_mem u j).2 (hbot_mem u j').2)
      obtain ⟨ρ, hρ, hlρ, h1⟩ := honray u j ψ
        ⟨((le_max_left _ _).trans_lt hψ).le, hψ'.le⟩
      obtain ⟨ρ', hρ', -, h2⟩ := honray u j' ψ
        ⟨((le_max_right _ _).trans_lt hψ).le, hψ'.le⟩
      have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => by
        rw [← h0, hl0] at hlρ
        exact hψ'.ne hlρ.symm
      exact ((L.star (site u)).rayCurve_injective
        ⟨hρ0, hρ.2.trans ((L.piece _).a_mem j).2.le⟩
        ⟨hρ'.1, hρ'.2.trans ((L.piece _).a_mem j').2.le⟩
        (h1.trans (by rw [e]; exact h2.symm))).1
    · by_contra hne
      push Not at hne
      set K := ⋃ σ, L.curve σ '' Icc 0 1 with hK
      have hKc : IsClosed K := isClosed_iUnion_of_finite fun σ =>
        (isCompact_Icc.image_of_continuousOn (L.cuts.smooth σ).continuousOn).isClosed
      have hsub : Y.poleArc u right '' Ico 0 (π / 2) ⊆ K := by
        rintro _ ⟨ψ, hψ, rfl⟩
        rcases hat u right ψ ⟨hlo0.le.trans hψ.1, hψ.2⟩ with ⟨j, hj, -⟩ | ⟨σ, s, hs, e⟩
        · exact absurd hj (hne j)
        · exact mem_iUnion.2 ⟨σ, s, hs, e⟩
      have hcl := ((Y.continuousOn_poleArc hc hε u right).mono
        ((closure_Ico (by positivity : (0 : ℝ) ≠ π / 2)).le.trans hhalf)).image_closure
      rw [closure_Ico (by positivity : (0 : ℝ) ≠ π / 2)] at hcl
      obtain ⟨σ, s, hs, e⟩ := mem_iUnion.1 (closure_minimal hsub hKc
        (hcl (mem_image_of_mem _ (right_mem_Icc.2 (by positivity : (0 : ℝ) ≤ π / 2)))))
      exact (L.curve_mem σ hs).2
        ⟨site u, (hpoint u).trans ((Y.poleArc_pole u right).symm.trans e.symm)⟩
  set ray : ∀ u, Bool → Fin (L.size (site u)) := fun u => (Equiv.ofBijective _ (hbij u)).symm
    with hraydef
  have hside : ∀ u right, sideOf u (ray u right) = right := fun u right =>
    (Equiv.ofBijective _ (hbij u)).apply_symm_apply right
  have huniq : ∀ u j right, sideOf u j = right → j = ray u right := fun u j right h =>
    (hbij u).1 (h.trans (hside u right).symm)
  -- the segments from the slots to the margins
  have hseg : ∀ u right, ∃ h : ℝ → ℝ, ContinuousOn h (Icc lo (bot u (ray u right))) ∧
      InjOn h (Icc lo (bot u (ray u right))) ∧
      h (bot u (ray u right)) = level (L.rayEnd (site u) (ray u right)).2 ∧
      ∀ ψ ∈ Icc lo (bot u (ray u right)), h ψ ∈ Icc (0 : ℝ) 1 ∧
        L.curve (L.rayEnd (site u) (ray u right)).1 (h ψ) = Y.poleArc u right ψ := by
    intro u right
    set j := ray u right with hj
    have hlt : lo < bot u j := hlo0.trans_le (hbot_mem u j).1
    have hsub : Icc lo (bot u j) ⊆ Icc lo (π / 2) := Icc_subset_Icc_right (hbot_mem u j).2.le
    obtain ⟨σ, h, hh, hhi, hspec⟩ := exists_lift_of_cover (μ := Y.poleArc u right)
      (g := L.curve) (p := fun _ => 0) (q := fun _ => 1) hlt
      ((Y.continuousOn_poleArc hc hε u right).mono hsub)
      (fun x hx y hy e => (Y.poleArc_injective hc hε (hsub hx) (hsub hy) e).2.1)
      (fun σ => (L.cuts.smooth σ).continuousOn)
      (fun σ x hx y hy e => (L.cuts.injective σ σ x hx y hy e).2)
      (fun ψ hψ => by
        rcases hat u right ψ ⟨hψ.1.le, hψ.2.trans (hbot_mem u j).2⟩ with ⟨j', hj', hle⟩ | h
        · rw [huniq u j' right hj'] at hle
          exact absurd hle hψ.2.not_ge
        · obtain ⟨σ, s, hs, e⟩ := h
          exact ⟨σ, s, hs, e⟩)
      (fun ψ _ σ σ' ⟨s, hs, e⟩ ⟨s', hs', e'⟩ =>
        (L.cuts.injective σ σ' s hs s' hs' (e.trans e'.symm)).1)
    have hend := hspec _ (right_mem_Icc.2 hlt.le)
    obtain ⟨rfl, he⟩ := L.cuts.injective σ (L.rayEnd (site u) j).1 _ hend.1 _ (level_mem _)
      (hend.2.trans (by
        rw [L.curve_rayEnd, hbot, ← (hlspec u j _
          (right_mem_Icc.2 ((L.piece (site u)).a_mem j).1.le)).2, hside]))
    exact ⟨h, hh, hhi, he, hspec⟩
  choose time htc hti hte hts using hseg
  refine ⟨ray, fun u right => bot u (ray u right), time,
    fun u => (Equiv.ofBijective _ (hbij u)).symm.bijective, fun u right =>
      ⟨hbot_mem u _, htc u right, hti u right, hte u right, hts u right,
        fun σ s hs ψ hψ e => ?_⟩⟩
  set j := ray u right with hj
  have key : ψ ≤ bot u j := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨ρ, hρ, hlρ, he⟩ := honray u j ψ ⟨hgt.le, hψ.2.le⟩
    rw [hside] at he
    have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => by
      rw [← h0, hl0] at hlρ
      exact hψ.2.ne hlρ.symm
    have hρR : ρ ∈ Ioc 0 (L.disc (site u)).radius :=
      ⟨hρ0, hρ.2.trans ((L.piece _).a_mem j).2.le⟩
    obtain ⟨e', j', -, ρ', hρ', heq, -⟩ := L.cuts.tail (site u) σ s hs
      ((he.trans e.symm) ▸ ((L.star _).rayCurve_mem (Ioc_subset_Icc_self hρR)).2)
    obtain ⟨rfl, rfl⟩ := (L.star _).rayCurve_injective hρR
      ⟨((L.piece _).a_mem j').1.le.trans hρ'.1, hρ'.2⟩ ((he.trans e.symm).trans heq)
    rw [le_antisymm hρ.2 hρ'.1] at hlρ
    exact hgt.ne hlρ
  obtain ⟨h1, h2⟩ := hts u right ψ ⟨hψ.1, key⟩
  obtain ⟨h3, h4⟩ := L.cuts.injective σ _ s hs _ h1 (e.trans h2.symm)
  exact ⟨h3, key, h4⟩

end DefectTQFT.FRS

end
