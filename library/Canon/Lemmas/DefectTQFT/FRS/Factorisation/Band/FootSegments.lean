/-
The segments at the two ends of a cut interval in the uncut sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.FootDirections
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.RestPatch

/-!
# Segments at the ends of the interval

The segments of a cut sheet which end at its two poles are cut off where they pass the slots of
the pieces at the ends of the interval; what is left of them is carried to the uncut sheet, in
the same direction and with the same colour.

## Main definitions

* `DefectTQFT.FRS.FootSegments L P site c₀ S`: these segments.

## Main results

* `DefectTQFT.FRS.exists_footSegments`: they exist.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f ε M N U U' ψ ψ'} {cY : BoundaryCollar Y.sheet.carrier}
  {c : BoundaryCollar X.carrier} {G : Set X.carrier} {b φ₁ : ℝ} {e : ℝ → ℝ}

/-- What is put in the place of the segments at the two poles. -/
structure FootSegments (L : Layout cY) (P : SheetPatch Y.sheet X) (site : Bool → L.Site)
    (c₀ : ℝ) (S : StripPieces f c b φ₁ e G) where
  /-- The segments. -/
  Seg : Type
  [fintypeSeg : Fintype Seg]
  /-- Their curves. -/
  curve : Seg → ℝ → X.carrier
  /-- The rays of their ends. -/
  slot : Seg × Bool → (Σ i, Fin (L.size i)) ⊕ Σ i, Fin (S.size i)
  slot_injective : Function.Injective slot
  range_slot : range slot = Sum.inl '' (L.ray '' {z | ∃ e, (L.ray (z.1, e)).1 ∈ range site} ∩
      {r | r.1 ∉ range site}) ∪
    Sum.inr '' range fun p : Bool × Bool => ⟨some p.1, if p.2 then S.up p.1 else S.down p.1⟩
  smooth : ∀ τ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve τ) (Icc 0 1)
  regular : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve τ) (Icc 0 1) s 1 ≠ 0
  injective : ∀ τ τ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    curve τ s = curve τ' s' → τ = τ' ∧ s = s'
  on_boundary : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
    curve τ s ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt
  /-- Each is an increasing affine restriction of an old segment at a pole, with its colour. -/
  along : ∀ τ, ∃ σ, (∃ e', (L.ray (σ, e')).1 ∈ range site) ∧ ∃ m₁ > (0 : ℝ), ∃ n₁ : ℝ,
    (∀ s ∈ Icc (0 : ℝ) 1, m₁ * s + n₁ ∈ Icc (0 : ℝ) 1 ∧
      L.curve σ (m₁ * s + n₁) ∈ P.toPart.source ∧ P.toPart (L.curve σ (m₁ * s + n₁)) = curve τ s) ∧
    Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2) (slot (τ, false)) =
      (L.piece (L.ray (σ, false)).1).col (L.ray (σ, false)).2
  curve_point : ∀ τ e', curve τ (level e') = Sum.elim
    (fun z => P.toPart ((L.disc z.1).rayCurve (L.angle z.1) z.2 ((L.piece z.1).a z.2)))
    (fun z => (S.disc z.1).rayCurve (S.angle z.1) z.2 ((S.piece z.1).a z.2)) (slot (τ, e'))
  velocity : ∀ τ e', ∃ t > (0 : ℝ), -outward e' •
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve τ) (Icc 0 1) (level e') 1 :
      EuclideanSpace ℝ (Fin 2)) = t • Sum.elim
    (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (P.toPart ∘ (L.disc z.1).rayCurve (L.angle z.1) z.2) (Icc 0 (L.disc z.1).radius)
      ((L.piece z.1).a z.2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((S.disc z.1).rayCurve (S.angle z.1) z.2)
      (Icc 0 (S.disc z.1).radius) ((S.piece z.1).a z.2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    (slot (τ, e'))
  directed : ∀ τ e', Sum.elim (fun z => (L.piece z.1).out z.2) (fun z => (S.piece z.1).out z.2)
    (slot (τ, e')) = !e'
  colour : ∀ τ,
    Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2) (slot (τ, false)) =
      Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2) (slot (τ, true))
  /-- What they leave of the boundary is covered by the rays at the ends of the interval. -/
  cover : ∀ x ∈ (𝓡∂ 2).boundary X.carrier,
    (∃ y ∈ P.toPart.source, P.toPart y = x ∧ ((∃ i ∉ range site, y = L.point i) ∨
      (∃ i ∉ range site, ∃ j, ∃ ρ ∈ Ioo 0 ((L.piece i).a j),
        y = (L.disc i).rayCurve (L.angle i) j ρ) ∨
      ∃ σ, (∀ e', (L.ray (σ, e')).1 ∉ range site) ∧ ∃ s ∈ Icc (0 : ℝ) 1, L.curve σ s = y)) ∨
    (∃ right, x = S.point (some right)) ∨
    (∃ right j, ∃ ρ ∈ Ioo 0 ((S.piece (some right)).a j),
      x = (S.disc (some right)).rayCurve (S.angle _) j ρ) ∨
    ∃ τ, ∃ s ∈ Icc (0 : ℝ) 1, curve τ s = x
  tail_old : ∀ i ∉ range site, ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
    curve τ s ∈ P.toPart '' (L.disc i).carrier →
      ∃ e' j, slot (τ, e') = .inl ⟨i, j⟩ ∧ ∃ ρ ∈ Icc ((L.piece i).a j) (L.disc i).radius,
        curve τ s = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ) ∧
        ∀ s' ∈ uIcc (level e') s, ∃ ρ' ∈ Icc ((L.piece i).a j) ρ,
          curve τ s' = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ')
  tail : ∀ i τ, ∀ s ∈ Icc (0 : ℝ) 1, curve τ s ∈ (S.disc i).carrier →
    ∃ e' j, slot (τ, e') = .inr ⟨i, j⟩ ∧ ∃ ρ ∈ Icc ((S.piece i).a j) (S.disc i).radius,
      curve τ s = (S.disc i).rayCurve (S.angle i) j ρ ∧
      ∀ s' ∈ uIcc (level e') s, ∃ ρ' ∈ Icc ((S.piece i).a j) ρ,
        curve τ s' = (S.disc i).rayCurve (S.angle i) j ρ'
  /-- The other segments stay off the half-discs with their margins. -/
  kept_off : ∀ σ, (∀ e', (L.ray (σ, e')).1 ∉ range site) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ b',
    L.curve σ s ∉ Y.capRegion c₀ b'

omit [RightRigidCategory C] in
/-- **The segments at the ends of the interval exist.** -/
theorem exists_footSegments (hf : IsIntervalCollar X f ε M N) {r : ℝ → ℝ} (hr : IsLineRadius r)
    {a : ℝ} (hc : IsChordCollar f c r a φ₁) (L : Layout cY) (P : SheetPatch Y.sheet X)
    (hF : P.Follows cY c) (hPs : P.toPart.source = (⋃ b, Y.capRegion 0 b)ᶜ)
    (hP : ∀ x ∉ f '' chord, P.toPart (Y.rest x) = x) {c₀ : ℝ} (hφ₁ : 0 < φ₁) (hc₀ : φ₁ ≤ c₀)
    (hc₀ε : c₀ < ε) (hb : b ∈ Ioc 0 (φ₁ / 100)) (he : IsEdgeHeight e) {site : Bool → L.Site}
    (hsite : ∀ b', L.point (site b') = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b')) ∧
      L.region (site b') = Y.capRegion c₀ b' ∧ (L.disc (site b')).carrier ⊆ Y.capRegion 0 b' ∧
      ∀ j, (L.disc (site b')).rayCurve (L.angle (site b')) j ((L.piece (site b')).a j) ∈
        (𝓡∂ 2).boundary Y.sheet.carrier)
    (hapart : ∀ i i', i ≠ i' → Disjoint (L.disc i).carrier (L.region i'))
    (hcap : ∀ b', L.carrier ∩ Y.capRegion c₀ b' ⊆ (𝓡∂ 2).boundary Y.sheet.carrier)
    (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
      f z ∈ edgeArc f c b e))
    (S : StripPieces f c b φ₁ e G) :
    Nonempty (FootSegments L P site c₀ S) := by
  classical
  obtain ⟨hε, hε1⟩ := hf.width
  have hφ : φ₁ ∈ Ioo 0 ε := ⟨hφ₁, hc₀.trans_lt hc₀ε⟩
  have hc0 : c₀ ∈ Ioo 0 ε := ⟨hφ₁.trans_le hc₀, hc₀ε⟩
  set lo := -Real.arcsin c₀ with hlo
  set β := seamAngle b with hβdef
  have hβ : 0 < β := seamAngle_pos hb.1
  have hβφ : β < φ₁ := StripPieces.seamAngle_lt hb
  have hloφ : lo ≤ -φ₁ := by
    refine neg_le_neg ?_
    rw [← Real.arcsin_sin (x := φ₁) (by linarith [Real.pi_pos])
      (by linarith [hφ.2, Real.two_le_pi])]
    exact Real.monotone_arcsin ((Real.sin_le hφ₁.le).trans hc₀)
  have hloβ : lo < -β := hloφ.trans_lt (neg_lt_neg hβφ)
  have hlev := fun e => Layout.level_mem e
  have hpoint := fun u => (hsite u).1
  have hregion := fun u => (hsite u).2.1
  have hdisc := fun u => (hsite u).2.2.1
  obtain ⟨ray, low, time, hray, hends⟩ :=
    L.exists_poleEnds hc0 hε1 hpoint hregion hdisc hapart hcap
  -- the four ends at the poles, by the side of the pole and that of the diameter
  set z : Bool × Bool → L.Seg × Bool := fun p => L.rayEnd (site p.1) (ray p.1 p.2) with hz
  have hzray : ∀ p, L.ray (z p) = ⟨site p.1, ray p.1 p.2⟩ := fun p => L.ray_rayEnd _ _
  have hsite_inj : ∀ {u u'}, site u = site u' → u = u' := fun {u u'} h =>
    Sum.inr_injective (Y.bdryEquiv.injective (Y.sheet.bdryPt_injective
      ((hpoint u).symm.trans ((congrArg L.point h).trans (hpoint u')))))
  have hz_inj : Function.Injective z := by
    intro p q hpq
    have h := (hzray p).symm.trans ((congrArg L.ray hpq).trans (hzray q))
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨u, s⟩ := p
    obtain ⟨u', s'⟩ := q
    obtain rfl : u = u' := hsite_inj h1
    exact Prod.ext rfl ((hray u).1 (eq_of_heq h2))
  have hpole : ∀ x : L.Seg × Bool, (L.ray x).1 ∈ range site ↔ x ∈ range z := by
    refine fun x => ⟨fun ⟨u, hu⟩ => ?_, ?_⟩
    · rcases hlx : L.ray x with ⟨i, j⟩
      rw [hlx] at hu
      obtain rfl : site u = i := hu
      obtain ⟨s, rfl⟩ := (hray u).2 j
      exact ⟨(u, s), L.cuts.bijective.1 ((hzray (u, s)).trans hlx.symm)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, by rw [hzray]⟩
  -- the times at which the segments pass the slots of the interval
  set T : L.Seg × Bool → ℝ :=
    Function.extend z (fun p => time p.1 p.2 (-β)) (fun x => level x.2) with hT
  have hTz : ∀ p, T (z p) = time p.1 p.2 (-β) := fun p => hz_inj.extend_apply _ _ p
  have hTn : ∀ x, x ∉ range z → T x = level x.2 := fun x hx => Function.extend_apply' _ _ _ hx
  have hmemlow : ∀ p : Bool × Bool, lo < low p.1 p.2 ∧ -β < low p.1 p.2 := fun p =>
    ⟨by linarith [(hends p.1 p.2).1.1], by linarith [(hends p.1 p.2).1.1]⟩
  have hβmem : ∀ p : Bool × Bool, -β ∈ Icc lo (low p.1 p.2) := fun p =>
    ⟨hloβ.le, (hmemlow p).2.le⟩
  have hmono : ∀ p : Bool × Bool,
      ((z p).2 = false → StrictAntiOn (time p.1 p.2) (Icc lo (low p.1 p.2))) ∧
        ((z p).2 = true → StrictMonoOn (time p.1 p.2) (Icc lo (low p.1 p.2))) := fun p => by
    obtain ⟨-, hcont, hinj, hlast, hspec, -⟩ := hends p.1 p.2
    have hle := (hmemlow p).1
    rcases hcont.strictMonoOn_of_injOn_Icc' hle.le hinj with hm | hm
    · refine ⟨fun h => ?_, fun _ => hm⟩
      have h1 := hm (left_mem_Icc.2 hle.le) (right_mem_Icc.2 hle.le) hle
      rw [hlast, show (L.rayEnd (site p.1) (ray p.1 p.2)).2 = false from h,
        show level false = (0 : ℝ) from rfl] at h1
      linarith [(hspec lo (left_mem_Icc.2 hle.le)).1.1]
    · refine ⟨fun _ => hm, fun h => ?_⟩
      have h1 := hm (left_mem_Icc.2 hle.le) (right_mem_Icc.2 hle.le) hle
      rw [hlast, show (L.rayEnd (site p.1) (ray p.1 p.2)).2 = true from h,
        show level true = (1 : ℝ) from rfl] at h1
      linarith [(hspec lo (left_mem_Icc.2 hle.le)).1.2]
  have hcurve : ∀ (p : Bool × Bool), ∀ ψ ∈ Icc lo (low p.1 p.2), time p.1 p.2 ψ ∈ Icc (0 : ℝ) 1 ∧
      L.curve (z p).1 (time p.1 p.2 ψ) = Y.poleArc p.1 p.2 ψ := fun p ψ hψ =>
    (hends p.1 p.2).2.2.2.2.1 ψ hψ
  have hmeet : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Bool × Bool, ∀ ψ ∈ Ico lo (π / 2),
      L.curve σ s = Y.poleArc p.1 p.2 ψ →
      σ = (z p).1 ∧ ψ ≤ low p.1 p.2 ∧ s = time p.1 p.2 ψ := fun σ s hs p ψ hψ h =>
    (hends p.1 p.2).2.2.2.2.2 σ s hs ψ hψ h
  have hTmem : ∀ x, T x ∈ Icc (0 : ℝ) 1 := fun x => by
    by_cases hx : x ∈ range z
    · obtain ⟨p, rfl⟩ := hx
      rw [hTz]
      exact (hcurve p _ (hβmem p)).1
    · rw [hTn x hx]
      exact hlev _
  have hcut : ∀ p, ∀ s ∈ uIcc (level (z p).2) (T (z p)), ∃ ψ ∈ Icc (-β) (low p.1 p.2),
      time p.1 p.2 ψ = s := fun p s hs => by
    have hsub : Icc (-β) (low p.1 p.2) ⊆ Icc lo (low p.1 p.2) := Icc_subset_Icc_left hloβ.le
    obtain ⟨-, hcont, hinj, hlast, -⟩ := hends p.1 p.2
    rw [hTz, uIcc_comm, ← hlast,
      ← image_Icc_eq_uIcc (hmemlow p).2.le (hcont.mono hsub) (hinj.mono hsub)] at hs
    exact hs
  have hnotdisc : ∀ (i : L.Site) u y, i ≠ site u → y ∈ (L.disc i).carrier →
      y ∉ Y.capRegion c₀ u := fun i u y hne hy h =>
    disjoint_left.1 (hapart i (site u) hne) hy (hregion u ▸ h)
  have hendpt : ∀ σ e, (L.ray (σ, e)).1 ∉ range site → ∀ u,
      L.curve σ (level e) ∉ Y.capRegion c₀ u := fun σ e h u => by
    rw [L.cuts.point σ e]
    exact hnotdisc _ u _ (fun h' => h ⟨u, h'.symm⟩) ((L.star _).rayCurve_mem
      (Ioo_subset_Icc_self ((L.piece _).a_mem _))).2
  have hlt : ∀ σ, (∃ e, (σ, e) ∈ range z) → T (σ, false) < T (σ, true) := by
    intro σ hσ
    by_cases h0 : (σ, false) ∈ range z
    · obtain ⟨p, hp⟩ := h0
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨ψ, hψ, hψe⟩ := hcut p (T (σ, true)) (by
        rw [hp]
        exact mem_uIcc.2 (.inl ⟨(hTmem _).1, hle⟩))
      have hψ' : ψ ∈ Icc lo (low p.1 p.2) := ⟨hloβ.le.trans hψ.1, hψ.2⟩
      have hq1 := (hcurve p ψ hψ').2
      rw [hψe, hp] at hq1
      by_cases h1 : (σ, true) ∈ range z
      · obtain ⟨q, hq⟩ := h1
        have hq2 := (hcurve q _ (hβmem q)).2
        rw [← hTz, hq] at hq2
        obtain ⟨hu, -, hs⟩ := Y.poleArc_injective hc0 hε1
          ⟨hψ'.1, hψ'.2.trans (hends p.1 p.2).1.2.le⟩
          ⟨hloβ.le, (hmemlow q).2.le.trans (hends q.1 q.2).1.2.le⟩ (hq1.symm.trans hq2)
        obtain rfl : p = q := Prod.ext hu (hs (hψ.2.trans_lt (hends p.1 p.2).1.2))
        exact Bool.false_ne_true (Prod.mk.inj (hp.symm.trans hq)).2
      · rw [hTn _ h1] at hq1
        exact hendpt σ true (fun h => h1 ((hpole _).1 h)) p.1 (hq1 ▸
          Y.poleArc_mem_capRegion hc0 hε1 p.1 p.2 ⟨hψ'.1, hψ'.2.trans (hends p.1 p.2).1.2.le⟩)
    · obtain ⟨e, he⟩ := hσ
      cases e
      · exact absurd he h0
      obtain ⟨p, hp⟩ := he
      rw [hTn _ h0]
      refine (hTmem _).1.lt_of_ne fun h => ?_
      have hq1 := (hcurve p _ (hβmem p)).2
      rw [← hTz, hp, ← h] at hq1
      exact hendpt σ false (fun h => h0 ((hpole _).1 h)) p.1 (hq1 ▸
        Y.poleArc_mem_capRegion hc0 hε1 p.1 p.2
          ⟨hloβ.le, (hmemlow p).2.le.trans (hends p.1 p.2).1.2.le⟩)
  -- the part of a segment beyond the slots
  have hout : ∀ σ, ∀ s ∈ Icc (T (σ, false)) (T (σ, true)), ∀ p : Bool × Bool,
      ∀ ψ ∈ Ico lo (π / 2), L.curve σ s = Y.poleArc p.1 p.2 ψ → ψ ≤ -β := by
    intro σ s hs p ψ hψ h
    obtain ⟨rfl, hle, rfl⟩ := hmeet σ s
      ⟨(hTmem _).1.trans hs.1, hs.2.trans (hTmem _).2⟩ p ψ hψ h
    by_contra hgt
    rw [not_le] at hgt
    have hT' := hTz p
    have heta : z p = ((z p).1, (z p).2) := rfl
    cases hb' : (z p).2 with
    | false =>
      rw [heta, hb'] at hT'
      exact ((hmono p).1 hb' (hβmem p) ⟨hψ.1, hle⟩ hgt).not_ge (hT' ▸ hs.1)
    | true =>
      rw [heta, hb'] at hT'
      exact ((hmono p).2 hb' (hβmem p) ⟨hψ.1, hle⟩ hgt).not_ge (hT' ▸ hs.2)
  have htouch : ∀ σ, (∀ e', (L.ray (σ, e')).1 ∉ range site) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u,
      L.curve σ s ∉ Y.capRegion c₀ u := by
    intro σ hσ s hs u hmem
    obtain ⟨right, ψ, hψ, he'⟩ := Y.exists_eq_poleArc hc0 ⟨hc0.1.le, le_rfl⟩ hmem
      (hcap u ⟨(L.curve_mem σ hs).1, hmem⟩)
    rcases hψ.2.eq_or_lt with hψe | hψlt
    · exact (L.curve_mem σ hs).2 ⟨site u, (hpoint u).trans ((Y.poleArc_pole u right).symm.trans
        (hψe ▸ he'.symm))⟩
    · obtain ⟨h1, -, -⟩ := hmeet σ s hs (u, right) ψ ⟨hψ.1, hψlt⟩ he'
      exact hσ (z (u, right)).2 ((hpole _).2 ⟨(u, right), Prod.ext h1.symm rfl⟩)
  let Seg := {σ : L.Seg // ∃ e', (L.ray (σ, e')).1 ∈ range site}
  have hSegz : ∀ τ : Seg, ∃ e, (τ.1, e) ∈ range z := fun τ =>
    τ.2.imp fun e h => (hpole _).1 h
  have hboundary : ∀ τ : Seg, ∀ s ∈ Icc (0 : ℝ) 1,
      L.curve τ.1 s ∈ (𝓡∂ 2).boundary Y.sheet.carrier \ range Y.sheet.bdryPt := fun τ => by
    obtain ⟨e, p, hp⟩ := hSegz τ
    refine (L.sides τ.1).resolve_right fun h => ?_
    have h1 := (hsite p.1).2.2.2 (ray p.1 p.2)
    rw [← L.curve_rayEnd, show L.rayEnd (site p.1) (ray p.1 p.2) = (τ.1, e) from hp] at h1
    exact h _ (hlev e) h1
  have hsource : ∀ τ : Seg, ∀ s ∈ Icc (T (τ.1, false)) (T (τ.1, true)),
      L.curve τ.1 s ∈ P.toPart.source := by
    intro τ s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨(hTmem _).1.trans hs.1, hs.2.trans (hTmem _).2⟩
    rw [hPs]
    intro hmem
    obtain ⟨u, hu⟩ := mem_iUnion.1 hmem
    obtain ⟨right, ψ, hψ, he'⟩ := Y.exists_eq_poleArc hc0 ⟨le_rfl, hc0.1.le⟩ hu
      (hboundary τ s hs').1
    rw [Real.arcsin_zero, neg_zero] at hψ
    rcases hψ.2.eq_or_lt with hψe | hψlt
    · exact (L.curve_mem τ.1 hs').2 ⟨site u, (hpoint u).trans
        ((Y.poleArc_pole u right).symm.trans (hψe ▸ he'.symm))⟩
    · have := hout τ.1 s hs (u, right) ψ ⟨by linarith [hψ.1], hψlt⟩ he'
      linarith [hψ.1]
  -- the new curves
  set m : Seg → ℝ := fun τ => T (τ.1, true) - T (τ.1, false) with hm
  set n : Seg → ℝ := fun τ => T (τ.1, false) with hn
  have hm0 : ∀ τ, 0 < m τ := fun τ => sub_pos.2 (hlt τ.1 (hSegz τ))
  have haffT : ∀ τ, MapsTo (fun s => m τ * s + n τ) (Icc 0 1)
      (Icc (T (τ.1, false)) (T (τ.1, true))) := fun τ s hs =>
    ⟨by nlinarith [hm0 τ, hs.1], by nlinarith [hm0 τ, hs.2]⟩
  have hafflev : ∀ τ e, m τ * level e + n τ = T (τ.1, e) := fun τ e => by
    cases e <;> simp [hm, hn, level]
  have haff : ∀ τ, MapsTo (fun s => m τ * s + n τ) (Icc 0 1) (Icc 0 1) := fun τ s hs =>
    ⟨(hTmem _).1.trans (haffT τ hs).1, (haffT τ hs).2.trans (hTmem _).2⟩
  set curve : Seg → ℝ → X.carrier := fun τ s => P.toPart (L.curve τ.1 (m τ * s + n τ))
    with hcurvedef
  have hsrc : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, L.curve τ.1 (m τ * s + n τ) ∈ P.toPart.source :=
    fun τ s hs => hsource τ _ (haffT τ hs)
  have hinner : ∀ τ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (L.curve τ.1 ∘ fun s => m τ * s + n τ)
      (Icc 0 1) := fun τ => (L.cuts.smooth τ.1).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffOn (haff τ)
  have hsmooth : ∀ τ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve τ) (Icc 0 1) := fun τ =>
    P.isSmoothPart.smooth.comp (hinner τ) (hsrc τ)
  have hLd : ∀ σ, ∀ s ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve σ) (Icc 0 1) s := fun σ s hs =>
    (L.cuts.smooth σ s hs).mdifferentiableWithinAt (by simp)
  have hvel : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve τ) (Icc 0 1) s 1 : EuclideanSpace ℝ (Fin 2)) =
        m τ • P.deriv (L.curve τ.1 (m τ * s + n τ))
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve τ.1) (Icc 0 1) (m τ * s + n τ) (1 : ℝ)) :=
    fun τ s hs => by
    refine (mfderivWithin_comp_affine (g := P.toPart ∘ L.curve τ.1) (haff τ) hs ?_).trans
      (congrArg (m τ • ·) (P.mfderivWithin_comp (hLd _ _ (haff τ hs))
        (uniqueDiffOn_Icc zero_lt_one _ (haff τ hs)).uniqueMDiffWithinAt (hsrc τ s hs)))
    exact ((P.hasMFDerivAt (hsrc τ s hs)).comp_hasMFDerivWithinAt _
      (hLd _ _ (haff τ hs)).hasMFDerivWithinAt).mdifferentiableWithinAt
  have hregular : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve τ) (Icc 0 1) s 1 ≠ 0 := fun τ s hs h => by
    refine smul_ne_zero (hm0 τ).ne' ?_ ((hvel τ s hs).symm.trans h)
    exact fun h' => L.cuts.regular τ.1 _ (haff τ hs)
      ((P.bijective_deriv (hsrc τ s hs)).1 (h'.trans (map_zero _).symm))
  have honb : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
      curve τ s ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := fun τ s hs => by
    have hm' := hsrc τ s hs
    have hb' := hboundary τ _ (haff τ hs)
    refine ⟨(P.boundary_iff _ hm').2 hb'.1, fun ⟨b', e'⟩ => ?_⟩
    have ht : X.bdryPt b' ∈ P.toPart.target := e'.symm ▸ P.toPart.map_source hm'
    obtain ⟨⟨b₀, hb₀⟩, eb⟩ := P.bdry.surjective ⟨b', ht⟩
    refine hb'.2 ⟨b₀, P.toPart.injOn hb₀ hm' ((P.bdry_pt ⟨b₀, hb₀⟩).symm.trans ?_)⟩
    rw [eb]
    exact e'
  -- the slots
  set footSlot : Bool × Bool → (Σ i, Fin (L.size i)) ⊕ Σ i, Fin (S.size i) :=
    fun p => .inr ⟨some p.2, S.foot p.2 p.1⟩ with hfootSlot
  set slot : Seg × Bool → (Σ i, Fin (L.size i)) ⊕ Σ i, Fin (S.size i) := fun x =>
    Function.extend z footSlot (fun y => .inl (L.ray y)) (x.1.1, x.2) with hslotdef
  have hslotz : ∀ (τ : Seg) e p, z p = (τ.1, e) → slot (τ, e) = footSlot p := fun τ e p hp => by
    show Function.extend z footSlot (fun y => .inl (L.ray y)) (τ.1, e) = _
    rw [← hp, hz_inj.extend_apply]
  have hslotn : ∀ (τ : Seg) e, (τ.1, e) ∉ range z → slot (τ, e) = .inl (L.ray (τ.1, e)) :=
    fun τ e h => Function.extend_apply' _ _ _ h
  have hfootpt : ∀ p : Bool × Bool, P.toPart (Y.poleArc p.1 p.2 (-β)) =
      (S.disc (some p.2)).rayCurve (S.angle _) (S.foot p.2 p.1)
        ((S.piece (some p.2)).a (S.foot p.2 p.1)) := fun p => by
    obtain ⟨hoff, hrest⟩ := Y.rest_endArc hc0 hf p.1 p.2 (ψ := -β) ⟨hloβ.le, by linarith⟩
    rw [← hrest, hP _ hoff, S.foot_point hc hf hr hφ hb]
  have hpt : ∀ τ e', curve τ (level e') = Sum.elim
      (fun z => P.toPart ((L.disc z.1).rayCurve (L.angle z.1) z.2 ((L.piece z.1).a z.2)))
      (fun z => (S.disc z.1).rayCurve (S.angle z.1) z.2 ((S.piece z.1).a z.2))
      (slot (τ, e')) := fun τ e' => by
    show P.toPart (L.curve τ.1 (m τ * level e' + n τ)) = _
    rw [hafflev]
    by_cases h : (τ.1, e') ∈ range z
    · obtain ⟨p, hp⟩ := h
      rw [hslotz τ e' p hp, ← hp, hTz]
      have hp1 : (z p).1 = τ.1 := congrArg Prod.fst hp
      rw [← hp1, (hcurve p _ (hβmem p)).2]
      exact hfootpt p
    · rw [hslotn τ e' h, hTn _ h]
      exact congrArg P.toPart (L.cuts.point τ.1 e')
  -- the velocities at the ends
  have hfootvel : ∀ p : Bool × Bool, L.curve (z p).1 (T (z p)) ∈ P.toPart.source →
      ∃ t > (0 : ℝ), -outward (z p).2 • P.deriv (L.curve (z p).1 (T (z p)))
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve (z p).1) (Icc 0 1) (T (z p)) (1 : ℝ)) =
      t • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((S.disc (some p.2)).rayCurve (S.angle _)
        (S.foot p.2 p.1)) (Icc 0 (S.disc (some p.2)).radius)
        ((S.piece (some p.2)).a (S.foot p.2 p.1)) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    intro p hmemT
    obtain ⟨hlow, hcont, hinj, -, hspec, -⟩ := hends p.1 p.2
    rw [hTz] at hmemT ⊢
    exact exists_velocity_foot hf hr hc P hP hφ hc0 hloφ hb he hG S (hLd _) (L.cuts.regular _)
      hlow.1 hcont hinj (hmono p) hspec hmemT
  have hvelocity : ∀ τ e', ∃ t > (0 : ℝ), -outward e' •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (curve τ) (Icc 0 1) (level e') 1 :
        EuclideanSpace ℝ (Fin 2)) = t • Sum.elim
      (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (P.toPart ∘ (L.disc z.1).rayCurve (L.angle z.1) z.2) (Icc 0 (L.disc z.1).radius)
        ((L.piece z.1).a z.2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (fun z => (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) ((S.disc z.1).rayCurve (S.angle z.1) z.2)
        (Icc 0 (S.disc z.1).radius) ((S.piece z.1).a z.2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
      (slot (τ, e')) := by
    intro τ e'
    have hscale : ∀ (c' t : ℝ) (V W : EuclideanSpace ℝ (Fin 2)),
        -outward e' • V = t • W → -outward e' • c' • V = (c' * t) • W := fun c' t V W h => by
      rw [smul_comm, h, smul_smul]
    rw [hvel τ _ (hlev e')]
    have hmem' := hsrc τ _ (hlev e')
    rw [hafflev] at hmem' ⊢
    by_cases h : (τ.1, e') ∈ range z
    · obtain ⟨p, hp⟩ := h
      obtain ⟨t, ht, hv⟩ := hfootvel p (by rw [hp]; exact hmem')
      rw [hp] at hv
      refine ⟨m τ * t, mul_pos (hm0 τ) ht, ?_⟩
      rw [hslotz τ e' p hp]
      exact hscale _ _ _ _ hv
    · obtain ⟨t, ht, hv⟩ := L.cuts.velocity τ.1 e'
      refine ⟨m τ * t, mul_pos (hm0 τ) ht, ?_⟩
      rw [hslotn τ e' h]
      rw [hTn _ h] at hmem' ⊢
      set i := (L.ray (τ.1, e')).1 with hi
      set j := (L.ray (τ.1, e')).2 with hj
      have haR : (L.piece i).a j ∈ Icc 0 (L.disc i).radius :=
        Ioo_subset_Icc_self ((L.piece i).a_mem j)
      have hrd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ((L.disc i).rayCurve (L.angle i) j)
          (Icc 0 (L.disc i).radius) ((L.piece i).a j) :=
        (((L.disc i).contMDiffOn_coord_symm_comp (Net.contDiffOn_polar ((L.star i).smooth j) _)
          ((L.star i).mapsTo_polar j)) _ haR).mdifferentiableWithinAt (n := ∞) (by simp)
      have hptY : L.curve τ.1 (level e') = (L.disc i).rayCurve (L.angle i) j ((L.piece i).a j) :=
        L.cuts.point τ.1 e'
      show -outward e' • m τ • _ = (m τ * t) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (P.toPart ∘ (L.disc i).rayCurve (L.angle i) j) (Icc 0 (L.disc i).radius)
          ((L.piece i).a j) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
      erw [P.mfderivWithin_comp hrd (uniqueDiffOn_Icc (L.disc i).radius_pos _
        haR).uniqueMDiffWithinAt (hptY ▸ hmem')]
      rw [hptY]
      exact hscale _ _ _ _
        ((map_smul _ _ _).symm.trans ((congrArg _ hv).trans (map_smul _ _ _)))
  have hfor : ∀ τ e', c.IsForward X.orientation (c.push (curve τ (level e')))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c.push ∘ curve τ) (Icc 0 1) (level e') (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) := fun τ e' =>
    P.isForward_comp_affine hF (L.cuts.smooth τ.1) (L.cuts.regular τ.1)
      (fun s hs => (hboundary τ s hs).1)
      (L.isForward_zero τ.1 (hboundary τ 0 (left_mem_Icc.2 zero_le_one)).1)
      (hm0 τ) (haff τ) (hsrc τ) (hlev e')
  -- the slots are told apart
  have hfoot_inj : Function.Injective footSlot := fun p q h => by
    obtain ⟨u, right⟩ := p
    obtain ⟨u', right'⟩ := q
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
    obtain rfl : right = right' := Option.some_injective _ h1
    exact Prod.ext (S.foot_injective hc hf hr hφ hb right (eq_of_heq h2)) rfl
  have hslot_inj : Function.Injective slot := by
    rintro ⟨τ, e₁⟩ ⟨τ', e₂⟩ h
    have key : (τ.1, e₁) = (τ'.1, e₂) := by
      by_cases h1 : (τ.1, e₁) ∈ range z <;> by_cases h2 : (τ'.1, e₂) ∈ range z
      · obtain ⟨p, hp⟩ := h1
        obtain ⟨q, hq⟩ := h2
        rw [hslotz τ e₁ p hp, hslotz τ' e₂ q hq] at h
        rw [← hp, hfoot_inj h, hq]
      · obtain ⟨p, hp⟩ := h1
        rw [hslotz τ e₁ p hp, hslotn τ' e₂ h2] at h
        exact absurd h (by simp [hfootSlot])
      · obtain ⟨q, hq⟩ := h2
        rw [hslotn τ e₁ h1, hslotz τ' e₂ q hq] at h
        exact absurd h (by simp [hfootSlot])
      · rw [hslotn τ e₁ h1, hslotn τ' e₂ h2] at h
        exact L.cuts.bijective.1 (Sum.inl_injective h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj key
    exact Prod.ext (Subtype.ext h1) h2
  have hrange : range slot = Sum.inl '' (L.ray '' {x | ∃ e, (L.ray (x.1, e)).1 ∈ range site} ∩
      {r | r.1 ∉ range site}) ∪ Sum.inr '' range
        fun p : Bool × Bool => ⟨some p.1, if p.2 then S.up p.1 else S.down p.1⟩ := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨⟨τ, e₁⟩, rfl⟩
      by_cases h : (τ.1, e₁) ∈ range z
      · obtain ⟨p, hp⟩ := h
        exact .inr ⟨_, ⟨(p.2, p.1), rfl⟩, (hslotz τ e₁ p hp).symm⟩
      · exact .inl ⟨_, ⟨⟨(τ.1, e₁), τ.2, rfl⟩, fun h' => h ((hpole _).1 h')⟩,
          (hslotn τ e₁ h).symm⟩
    · rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hr'⟩, rfl⟩
      exact ⟨(⟨x.1, hx⟩, x.2), hslotn ⟨x.1, hx⟩ x.2 fun h => hr' ((hpole x).2 h)⟩
    · rintro _ ⟨_, ⟨⟨right, upper⟩, rfl⟩, rfl⟩
      exact ⟨(⟨(z (upper, right)).1, (z (upper, right)).2, (hpole _).2 ⟨(upper, right), rfl⟩⟩,
        (z (upper, right)).2), hslotz _ _ (upper, right) rfl⟩
  -- the colours
  have hcolour : ∀ τ e',
      Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2) (slot (τ, e')) =
        (L.piece (L.ray (τ.1, false)).1).col (L.ray (τ.1, false)).2 := by
    intro τ e'
    by_cases h : (τ.1, e') ∈ range z
    · obtain ⟨p, hp⟩ := h
      have hpt' := hpt τ e'
      rw [hslotz τ e' p hp] at hpt' ⊢
      refine ((S.piece (some p.2)).col_boundary (S.foot p.2 p.1)
        ⟨_, honb τ _ (hlev e')⟩ hpt').trans ?_
      rw [P.segmentLabel_eq_start (L.cuts.smooth τ.1).continuousOn (hboundary τ) (haff τ (hlev e'))
        (hsrc τ _ (hlev e')) rfl]
      exact ((L.piece (L.ray (τ.1, false)).1).col_boundary (L.ray (τ.1, false)).2
        ⟨L.curve τ.1 0, hboundary τ 0 (by simp)⟩ (L.cuts.point τ.1 false)).symm
    · rw [hslotn τ e' h]
      cases e'
      exacts [rfl, (L.colour τ.1).symm]
  -- the directions
  have hdirected : ∀ τ e', Sum.elim (fun z => (L.piece z.1).out z.2)
      (fun z => (S.piece z.1).out z.2) (slot (τ, e')) = !e' := by
    intro τ e'
    by_cases h : (τ.1, e') ∈ range z
    · obtain ⟨p, hp⟩ := h
      have hpt' := hpt τ e'
      obtain ⟨t, ht, hv⟩ := hvelocity τ e'
      rw [hslotz τ e' p hp] at hv hpt' ⊢
      exact (S.piece (some p.2)).out_eq_of_forward (S.star _) (hsmooth τ) (hregular τ)
        (fun s hs => (honb τ s hs).1) (hfor τ false) hpt' ht hv
    · rw [hslotn τ e' h]
      exact L.directed τ.1 e'
  -- the points of a segment at times between the slots
  have hback : ∀ (τ : Seg), ∀ s ∈ Icc (T (τ.1, false)) (T (τ.1, true)),
      (s - n τ) / m τ ∈ Icc (0 : ℝ) 1 ∧ m τ * ((s - n τ) / m τ) + n τ = s := fun τ s hs => by
    refine ⟨⟨div_nonneg (sub_nonneg.2 hs.1) (hm0 τ).le, (div_le_one (hm0 τ)).2 ?_⟩, ?_⟩
    · show s - T (τ.1, false) ≤ T (τ.1, true) - T (τ.1, false)
      linarith [hs.2]
    · rw [mul_div_cancel₀ _ (hm0 τ).ne']
      ring
  have hcover : ∀ x ∈ (𝓡∂ 2).boundary X.carrier,
      (∃ y ∈ P.toPart.source, P.toPart y = x ∧ ((∃ i ∉ range site, y = L.point i) ∨
        (∃ i ∉ range site, ∃ j, ∃ ρ ∈ Ioo 0 ((L.piece i).a j),
          y = (L.disc i).rayCurve (L.angle i) j ρ) ∨
        ∃ σ, (∀ e', (L.ray (σ, e')).1 ∉ range site) ∧ ∃ s ∈ Icc (0 : ℝ) 1, L.curve σ s = y)) ∨
      (∃ right, x = S.point (some right)) ∨
      (∃ right j, ∃ ρ ∈ Ioo 0 ((S.piece (some right)).a j),
        x = (S.disc (some right)).rayCurve (S.angle _) j ρ) ∨
      ∃ τ, ∃ s ∈ Icc (0 : ℝ) 1, curve τ s = x := by
    intro x hx
    by_cases hA : ∃ right φ, |φ| ≤ β ∧ x = f (endPolar right 1 φ)
    · obtain ⟨right, φ, hφβ, rfl⟩ := hA
      rcases hφβ.lt_or_eq with hlt' | heq
      · rcases S.eq_point_or_ray hf hr hc hφ hb hlt' with h | h
        exacts [.inr (.inl h), .inr (.inr (.inl h))]
      · obtain ⟨upper, rfl⟩ : ∃ upper, φ = side upper * -β := by
          rcases (abs_eq hβ.le).1 heq with h | h
          exacts [⟨false, by simp [side, h]⟩, ⟨true, by simp [side, h]⟩]
        set τ : Seg := ⟨(z (upper, right)).1, (z (upper, right)).2,
          (hpole _).2 ⟨(upper, right), rfl⟩⟩
        refine .inr (.inr (.inr ⟨τ, level (z (upper, right)).2, hlev _, ?_⟩))
        refine (hpt τ _).trans ?_
        show Sum.elim _ _ (slot (τ, (z (upper, right)).2)) = _
        rw [hslotz τ (z (upper, right)).2 (upper, right) rfl]
        exact S.foot_point hc hf hr hφ hb right upper
    · have hoff : x ∉ f '' chord := by
        rintro ⟨q, hq, rfl⟩
        have hsq := (hf.boundary q ⟨hq.1, by rw [hq.2, abs_zero]; exact hε⟩).1 hx
        exact hA ⟨decide (0 ≤ q.1), 0, by rw [abs_zero]; exact hβ.le, congrArg f
          ((eq_endPolar_arcsin hsq).trans (by rw [hq.2, Real.arcsin_zero]))⟩
      set y := Y.rest x
      have hys : y ∈ P.toPart.source := by
        rw [hPs, ← Y.image_rest_eq hf]
        exact mem_image_of_mem _ hoff
      have hPy : P.toPart y = x := hP x hoff
      have hnsite : ∀ i, y ∈ (L.disc i).carrier → i ∉ range site := by
        rintro _ hy ⟨u, rfl⟩
        rw [hPs] at hys
        exact hys (mem_iUnion.2 ⟨u, hdisc u hy⟩)
      rcases L.cuts.cover y (L.boundary_subset ((Y.rest_smooth x hoff).2.2.2 hx)) with
        ⟨i, hi⟩ | ⟨i, j, ρ, hρ, hi⟩ | ⟨σ, s, hs, hi⟩
      · refine .inl ⟨y, hys, hPy, .inl ⟨i, hnsite i (hi ▸ (L.disc i).openPart_subset_carrier
          (L.disc i).centrePt_mem_openPart), hi.trans (L.centre i)⟩⟩
      · exact .inl ⟨y, hys, hPy, .inr (.inl ⟨i, hnsite i (hi ▸ ((L.star i).rayCurve_mem
          ⟨hρ.1.le, hρ.2.le.trans ((L.piece i).a_mem j).2.le⟩).2), j, ρ, hρ, hi⟩)⟩
      by_cases hσ : ∀ e', (L.ray (σ, e')).1 ∉ range site
      · exact .inl ⟨y, hys, hPy, .inr (.inr ⟨σ, hσ, s, hs, hi⟩)⟩
      push Not at hσ
      set τ : Seg := ⟨σ, hσ⟩
      have hcutoff : ∀ e₁, s ∉ uIcc (level e₁) (T (σ, e₁)) ∨ s = T (σ, e₁) := by
        intro e₁
        refine (Classical.em _).symm.imp id fun hin => ?_
        by_cases h : (σ, e₁) ∈ range z
        · obtain ⟨p, hp⟩ := h
          obtain ⟨ψ, hψ, hψs⟩ := hcut p s (by rw [hp]; exact hin)
          have hψ' : ψ ∈ Icc lo (low p.1 p.2) := ⟨hloβ.le.trans hψ.1, hψ.2⟩
          have hy' : L.curve σ s = Y.poleArc p.1 p.2 ψ := by
            have := (hcurve p ψ hψ').2
            rwa [hψs, hp] at this
          exfalso
          rcases lt_or_ge ψ 0 with hneg | hge
          · obtain ⟨hoff', hrest⟩ := Y.rest_endArc hc0 hf p.1 p.2 (ψ := ψ) ⟨hψ'.1, hneg⟩
            refine hA ⟨p.2, side p.1 * ψ, ?_, ?_⟩
            · rw [StripPieces.abs_side_mul, abs_of_neg hneg]
              linarith [hψ.1]
            · rw [← hPy, ← hi, hy', ← hrest, hP _ hoff']
          · rw [hPs] at hys
            refine hys (mem_iUnion.2 ⟨p.1, hi ▸ hy' ▸ ?_⟩)
            refine mem_image_of_mem _ ⟨endPolar_mem_disc p.2 _ ⟨zero_le_one, le_rfl⟩, ?_⟩
            rw [side_mul_endPolar_snd, neg_zero]
            exact Real.sin_nonneg_of_nonneg_of_le_pi hge
              ((hψ.2.trans (hends p.1 p.2).1.2.le).trans (by linarith [Real.pi_pos]))
        · rw [hTn _ h] at hin ⊢
          simpa using hin
      have hsT : s ∈ Icc (T (τ.1, false)) (T (τ.1, true)) := by
        constructor
        · rcases hcutoff false with h | h
          · by_contra hle
            rw [not_le] at hle
            exact h (mem_uIcc.2 (.inl ⟨hs.1, hle.le⟩))
          · exact h.ge
        · rcases hcutoff true with h | h
          · by_contra hle
            rw [not_le] at hle
            exact h (mem_uIcc.2 (.inr ⟨hle.le, hs.2⟩))
          · exact h.le
      obtain ⟨h1, h2⟩ := hback τ s hsT
      refine .inr (.inr (.inr ⟨τ, _, h1, ?_⟩))
      show P.toPart (L.curve σ (m τ * ((s - n τ) / m τ) + n τ)) = x
      rw [h2, hi, hPy]
  -- the tails
  have haffu : ∀ τ e' s, ∀ s' ∈ uIcc (level e') s,
      m τ * s' + n τ ∈ uIcc (T (τ.1, e')) (m τ * s + n τ) := fun τ e' s s' h => by
    rw [← hafflev τ e']
    rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.2 (.inl ⟨by nlinarith [hm0 τ], by nlinarith [hm0 τ]⟩)
    · exact mem_uIcc.2 (.inr ⟨by nlinarith [hm0 τ], by nlinarith [hm0 τ]⟩)
  have htail_old : ∀ i ∉ range site, ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1,
      curve τ s ∈ P.toPart '' (L.disc i).carrier →
      ∃ e' j, slot (τ, e') = .inl ⟨i, j⟩ ∧ ∃ ρ ∈ Icc ((L.piece i).a j) (L.disc i).radius,
        curve τ s = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ) ∧
        ∀ s' ∈ uIcc (level e') s, ∃ ρ' ∈ Icc ((L.piece i).a j) ρ,
          curve τ s' = P.toPart ((L.disc i).rayCurve (L.angle i) j ρ') := by
    rintro i hi τ s hs ⟨y, hy, hye⟩
    have hys : y ∈ P.toPart.source := by
      rw [hPs]
      intro h
      obtain ⟨u, hu⟩ := mem_iUnion.1 h
      refine hnotdisc i u y (fun h' => hi ⟨u, h'.symm⟩) hy ?_
      obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hu
      exact mem_image_of_mem _ ⟨hq, by linarith [hc0.1]⟩
    have hy' : y = L.curve τ.1 (m τ * s + n τ) := P.toPart.injOn hys (hsrc τ s hs) hye
    obtain ⟨e', j, hej, ρ, hρ, heq, hall⟩ :=
      L.cuts.tail i τ.1 _ (haff τ hs) (hy' ▸ hy)
    have hnz : (τ.1, e') ∉ range z := fun h => hi (by
      have := (hpole _).2 h
      rwa [hej] at this)
    refine ⟨e', j, by rw [hslotn τ e' hnz, hej], ρ, hρ, congrArg P.toPart heq, fun s' hs' => ?_⟩
    obtain ⟨ρ', hρ', heq'⟩ := hall (m τ * s' + n τ) (by
      have := haffu τ e' s s' hs'
      rwa [hTn _ hnz] at this)
    exact ⟨ρ', hρ', congrArg P.toPart heq'⟩
  have htail : ∀ i τ, ∀ s ∈ Icc (0 : ℝ) 1, curve τ s ∈ (S.disc i).carrier →
      ∃ e' j, slot (τ, e') = .inr ⟨i, j⟩ ∧ ∃ ρ ∈ Icc ((S.piece i).a j) (S.disc i).radius,
        curve τ s = (S.disc i).rayCurve (S.angle i) j ρ ∧
        ∀ s' ∈ uIcc (level e') s, ∃ ρ' ∈ Icc ((S.piece i).a j) ρ,
          curve τ s' = (S.disc i).rayCurve (S.angle i) j ρ' := by
    intro i τ s hs hmem
    have hxb := (honb τ s hs).1
    rcases i with _ | right
    · rw [← ModelWithCorners.compl_interior] at hxb
      exact absurd (S.middle_interior hmem) hxb
    set s₁ := m τ * s + n τ
    obtain ⟨x₀, hx₀, hy₀⟩ := (Y.image_rest_eq hf).symm.subset (hPs ▸ hsrc τ s hs)
    have hxeq : curve τ s = x₀ := by
      show P.toPart (L.curve τ.1 s₁) = x₀
      rw [← hy₀, hP x₀ hx₀]
    have hcurveX : ∀ upper : Bool, ∀ ψ ∈ Ico lo 0,
        P.toPart (Y.poleArc upper right ψ) = f (endPolar right 1 (side upper * ψ)) :=
      fun upper ψ hψ => by
        obtain ⟨hoff', hrest⟩ := Y.rest_endArc hc0 hf upper right hψ
        rw [← hrest, hP _ hoff']
    have hxG : curve τ s ∈ G := by
      obtain ⟨q, ⟨hq, hq2⟩, hqe⟩ := S.region_subset _ (S.disc_subset _ hmem)
      rw [← hqe] at hxb ⊢
      exact (hG q hq hq2).2 (.inl hxb)
    have hne : curve τ s ≠ (S.disc (some right)).centrePt := fun h => hx₀ (by
      rw [← hxeq, h, S.centre, S.point_end]
      refine mem_image_of_mem f ⟨?_, rfl⟩
      show (side right) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
      cases right <;> simp [side])
    obtain ⟨j, ρ, hρ, hρe⟩ := (S.star (some right)).exists_rayCurve_eq ⟨hxG, hmem⟩ hne
    obtain ⟨upper, rfl⟩ := S.exists_eq_foot hc hf hr hφ hb he hG right j hρ (hρe ▸ hxb)
    obtain ⟨ψr, hψc, hψanti, hψ0, hψa, hψspec⟩ := S.exists_footRay hc hf hr hφ hb he hG right upper
    have haI := (S.piece (some right)).a_mem (S.foot right upper)
    have hρI : ρ ∈ Icc 0 (S.disc (some right)).radius := Ioc_subset_Icc_self hρ
    obtain ⟨hψI, hψe⟩ := hψspec ρ hρI
    have hψneg : ψr ρ < 0 := hψ0 ▸ hψanti (left_mem_Icc.2 (hρI.1.trans hρI.2)) hρI hρ.1
    have hψlo : ψr ρ ∈ Ico lo 0 := ⟨hloφ.trans hψI.1, hψneg⟩
    have hy : L.curve τ.1 s₁ = Y.poleArc upper right (ψr ρ) := by
      obtain ⟨hoff', hrest⟩ := Y.rest_endArc hc0 hf upper right hψlo
      rw [← hrest, ← hy₀, ← hxeq, ← hρe, hψe]
    have hψπ : ψr ρ ∈ Ico lo (π / 2) := ⟨hψlo.1, hψneg.trans (by positivity)⟩
    have hle := hout τ.1 s₁ (haffT τ hs) (upper, right) _ hψπ hy
    have haρ : (S.piece (some right)).a (S.foot right upper) ≤ ρ := by
      by_contra hlt'
      rw [not_le] at hlt'
      have := hψanti hρI (Ioo_subset_Icc_self haI) hlt'
      linarith
    obtain ⟨hσ, -, hs₁⟩ := hmeet τ.1 s₁ (haff τ hs) (upper, right) _ hψπ hy
    set p : Bool × Bool := (upper, right) with hpdef
    have hp : z p = (τ.1, (z p).2) := Prod.ext hσ.symm rfl
    refine ⟨(z p).2, S.foot right upper, hslotz τ _ p hp, ρ, ⟨haρ, hρ.2⟩, hρe.symm,
      fun s' hs' => ?_⟩
    have hs'' := haffu τ _ s s' hs'
    rw [← hp, hTz, show m τ * s + n τ = time upper right (ψr ρ) from hs₁, uIcc_comm] at hs''
    have hsubI : Icc (ψr ρ) (-β) ⊆ Icc lo (low upper right) :=
      Icc_subset_Icc hψlo.1 (hβmem p).2
    obtain ⟨-, hcont, hinj, -⟩ := hends upper right
    rw [← image_Icc_eq_uIcc hle (hcont.mono hsubI) (hinj.mono hsubI)] at hs''
    obtain ⟨ψ', hψ', hψ's⟩ := hs''
    have hsubρ : Icc ((S.piece (some right)).a (S.foot right upper)) ρ ⊆
        Icc 0 (S.disc (some right)).radius := Icc_subset_Icc haI.1.le hρ.2
    obtain ⟨ρ', hρ', rfl⟩ : ψ' ∈ ψr '' Icc ((S.piece (some right)).a (S.foot right upper)) ρ := by
      rw [image_Icc_eq_uIcc haρ (hψc.mono hsubρ) (hψanti.injOn.mono hsubρ), hψa]
      exact mem_uIcc.2 (.inr hψ')
    refine ⟨ρ', hρ', ?_⟩
    show P.toPart (L.curve τ.1 (m τ * s' + n τ)) = _
    rw [(hψspec ρ' (hsubρ hρ')).2, ← hψ's, hσ,
      (hcurve p _ (hsubI hψ')).2]
    exact hcurveX upper _ ⟨(hsubI hψ').1, hψ'.2.trans_lt (neg_neg_of_pos hβ)⟩
  exact ⟨{
    Seg := Seg
    fintypeSeg := Fintype.ofFinite Seg
    curve := curve
    slot := slot
    slot_injective := hslot_inj
    range_slot := hrange
    smooth := hsmooth
    regular := hregular
    injective := fun τ τ' s hs s' hs' h => by
      obtain ⟨h1, h2⟩ := L.cuts.injective τ.1 τ'.1 _ (haff τ hs) _ (haff τ' hs')
        (P.toPart.injOn (hsrc τ s hs) (hsrc τ' s' hs') h)
      obtain rfl : τ = τ' := Subtype.ext h1
      exact ⟨rfl, mul_left_cancel₀ (hm0 τ).ne' (add_right_cancel h2)⟩
    on_boundary := honb
    along := fun τ => ⟨τ.1, τ.2, m τ, hm0 τ, n τ,
      fun s hs => ⟨haff τ hs, hsrc τ s hs, rfl⟩, hcolour τ false⟩
    curve_point := hpt
    velocity := hvelocity
    directed := hdirected
    colour := fun τ => (hcolour τ false).trans (hcolour τ true).symm
    cover := hcover
    tail_old := htail_old
    tail := htail
    kept_off := htouch }⟩

end DefectTQFT.FRS

end
