/-
Layouts with a free band crossed by one segment.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Sites
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandNet
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandSegment

/-!
# Layouts at a circle to cut along

At a circle to cut along a sheet has a layout which keeps a band round the circle free of its
discs, regions, field charts and collar, and which crosses the band in one segment along the arc
of the band, from the site at the height `-1` to an edge at the height `7/8`.

## Main definitions

* `DefectTQFT.FRS.BandLayout`: such layouts.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.nonempty_bandLayout`: they exist.
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}

/-- A layout which keeps the band `|a| ≤ 13/16` free and crosses it in one segment along the arc
of the band, with field charts and columns for a double. -/
structure BandLayout (hf : IsCircleCollar X f ε) (D : Double X) where
  /-- The width of the band. -/
  width : ℝ
  width_pos : 0 < width
  width_mul : width * 3 < 2 * ε
  bulk_free : ∀ b, X.bulkPt b ∉ bandSet f width 3
  /-- The collar. -/
  collar : BoundaryCollar X.carrier
  collar_free : Disjoint (range collar.map) (bandSet f width (13 / 16))
  /-- The layout. -/
  layout : Layout collar
  band : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
    (bandMap f width q ∈ layout.carrier ↔ |q.2| = 1 ∨ bandMap f width q ∈ bandArc f width)
  free : ∀ i, layout.point i ∉ bandSet f width (13 / 16) ∧
    Disjoint (layout.disc i).carrier (bandSet f width (13 / 16)) ∧
    Disjoint (layout.region i) (bandSet f width (13 / 16))
  /-- The field charts. -/
  chart : X.Bulk → ℝ × ℝ → X.carrier
  /-- Their domains. -/
  domain : X.Bulk → Set (ℝ × ℝ)
  chart_apart : ∀ p p', p ≠ p' → Disjoint (chart p '' domain p) (chart p' '' domain p')
  isFieldChart : ∀ p, IsFieldChart p (chart p) (domain p)
  chart_free : ∀ p, Disjoint (chart p '' domain p) (bandSet f width (13 / 16))
  columns : ∀ i, ∀ p ∈ layout.marks i,
    (layout.piece i).part.HasColumns D p (chart p) (domain p)
  twists : ∀ i, (layout.piece i).part.HasTwists
  /-- The segment across the band. -/
  seg : layout.Seg
  /-- Its height. -/
  height : ℝ → ℝ
  lower_pt : layout.point (layout.ray (seg, false)).1 = arcPoint f width (-1)
  upper_pt : layout.point (layout.ray (seg, true)).1 = arcPoint f width (7 / 8)
  height_mono : StrictMonoOn height (Icc 0 1)
  height_smooth : ContDiffOn ℝ ∞ height (Icc 0 1)
  height_deriv : ∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin height (Icc 0 1) s
  height_zero : height 0 ∈ Ioo (-1) (-(13 / 16))
  height_one : height 1 ∈ Ioo (13 / 16) (7 / 8)
  curve_seg : ∀ s ∈ Icc (0 : ℝ) 1, layout.curve seg s = arcPoint f width (height s)
  curve_other : ∀ τ ≠ seg, ∀ s ∈ Icc (0 : ℝ) 1,
    layout.curve τ s ∉ arcPoint f width '' Ioo (-1) (7 / 8)
  cover_lower : ∀ a ∈ Ioo (-1) (height 0),
    ∃ ρ ∈ Ioo 0 ((layout.piece (layout.ray (seg, false)).1).a (layout.ray (seg, false)).2),
      (layout.disc (layout.ray (seg, false)).1).rayCurve (layout.angle _)
        (layout.ray (seg, false)).2 ρ = arcPoint f width a
  cover_upper : ∀ a ∈ Ioo (height 1) (7 / 8),
    ∃ ρ ∈ Ioo 0 ((layout.piece (layout.ray (seg, true)).1).a (layout.ray (seg, true)).2),
      (layout.disc (layout.ray (seg, true)).1).rayCurve (layout.angle _)
        (layout.ray (seg, true)).2 ρ = arcPoint f width a

namespace BandLayout

variable {hf : IsCircleCollar X f ε} {D : Double X} (B : BandLayout hf D)

omit [RightRigidCategory C] in
/-- The other segments avoid the free band. -/
theorem curve_notMem {τ : B.layout.Seg} (h : τ ≠ B.seg) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B.layout.curve τ s ∉ bandSet f B.width (13 / 16) := by
  rintro ⟨q, ⟨-, hq⟩, e⟩
  have hq1 : |q.2| ≤ 1 := hq.trans (by norm_num)
  have hm := (B.layout.curve_mem τ hs).1
  rw [← e] at hm
  obtain ⟨a, ha, e'⟩ := ((B.band q hq1).1 hm).resolve_left (hq.trans_lt (by norm_num)).ne
  obtain ⟨e'', -⟩ := (hf.bandMap_eq_iff B.width_pos (q := (crossingAngle a, a))
    (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul ((abs_le.2 ha).trans (by norm_num)))
    (IsCircleCollar.mul_abs_lt B.width_pos B.width_mul (hq1.trans (by norm_num)))).1 e'
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  exact B.curve_other τ h s hs
    ⟨a, by rw [show a = q.2 from e'']; constructor <;> linarith, e'.trans e⟩

end BandLayout

/-- **Layouts at a circle to cut along exist.** -/
theorem IsCircleCollar.nonempty_bandLayout (hf : IsCircleCollar X f ε) (D : Double X) :
    Nonempty (BandLayout hf D) := by
  obtain ⟨r, hr, hr3, hbulk, germ, chart, T, hchart, hgerm, hdisc, hband, hJ1, hJ0, hJ⟩ :=
    hf.exists_bandNet
  have hs : ∀ {s : ℝ}, s ≤ 3 → r * s < 2 * ε := fun h =>
    (mul_le_mul_of_nonneg_left h hr.le).trans_lt hr3
  have hi : ∀ {a : ℝ}, |a| ≤ 1 → a ∈ Icc (-3 : ℝ) 3 := fun h =>
    abs_le.1 (h.trans (by norm_num))
  set e := arcPoint f r (7 / 8) with he
  set I := arcPoint f r '' Ioo (-1) 1 with hI
  set K := T.carrier \ (T.junctions ∪ T.feet ∪ range X.bdryPt) with hK
  have hIK : I ⊆ K := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : |a| < 1 := abs_lt.2 ha
    refine ⟨(hband (crossingAngle a, a) ha'.le).2
      (Or.inr (mem_image_of_mem _ (abs_le.1 ha'.le))), ?_⟩
    rintro (h | ⟨b, hb⟩)
    · exact hJ (crossingAngle a, a) ha' h
    · exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
        (hf.bandMap_mem_interior hr (q := (crossingAngle a, a))
          (mul_abs_lt hr hr3 (ha'.le.trans (by norm_num))))
        ((show X.bdryPt b = bandMap f r (crossingAngle a, a) from hb) ▸ X.bdryPt_boundary b)
  have hint : bandSet f r (13 / 16) ⊆ (𝓡∂ 2).interior X.carrier :=
    hf.bandSet_subset_interior hr (hs (by norm_num))
  have he1 : e ∈ I := mem_image_of_mem _ (by norm_num : (7 / 8 : ℝ) ∈ Ioo (-1 : ℝ) 1)
  -- the component of the new site is the arc between the two ends
  have hcomp : connectedComponentIn K e = I := by
    have hcont : ContinuousOn (arcPoint f r) (Icc (-1) 1) := fun a ha =>
      (hf.contMDiffAt_arcPoint hr hr3 ((abs_le.2 ha).trans (by norm_num))
        ).continuousAt.continuousWithinAt
    refine Subset.antisymm (fun y hy => ?_)
      ((isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self)).subset_connectedComponentIn
        he1 hIK)
    have hsub := connectedComponentIn_subset K e
    set U := bandMap f r '' {q | |q.2| < 1} with hU
    have hUo : IsOpen U := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      exact Manifold.image_mem_nhds_of_isLocalDiffeomorphAt (hf.isLocalDiffeomorphAt_bandMap hr
        (mul_abs_lt hr hr3 (hq.le.trans (by norm_num))))
        ((isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hq)
    have hUI : U ∩ T.carrier ⊆ I := by
      rintro _ ⟨⟨q, hq, rfl⟩, hG⟩
      obtain ⟨a, ha, e'⟩ := ((hband q hq.le).1 hG).resolve_left (ne_of_lt hq)
      obtain ⟨h, -⟩ := (hf.bandMap_eq_iff hr (q := (crossingAngle a, a))
        (mul_abs_lt hr hr3 ((abs_le.2 ha).trans (by norm_num)))
        (mul_abs_lt hr hr3 (hq.le.trans (by norm_num)))).1 e'
      exact ⟨a, abs_lt.1 ((show a = q.2 from h) ▸ hq), e'⟩
    have hcover : connectedComponentIn K e ⊆ U ∪ (bandArc f r)ᶜ := fun z hz => by
      by_cases hzK : z ∈ bandArc f r
      · obtain ⟨a, ha, rfl⟩ := hzK
        refine Or.inl ⟨(crossingAngle a, a), abs_lt.2 ⟨ha.1.lt_of_ne fun h => ?_,
          ha.2.lt_of_ne fun h => ?_⟩, rfl⟩
        · exact (hsub hz).2 (Or.inl (Or.inl (h ▸ hJ0)))
        · exact (hsub hz).2 (Or.inl (Or.inl (h ▸ hJ1)))
      · exact Or.inr hzK
    by_contra hy'
    have hyK : y ∈ (bandArc f r)ᶜ := by
      intro h
      rcases hcover hy with h' | h'
      · exact hy' (hUI ⟨h', (hsub hy).1⟩)
      · exact h' h
    obtain ⟨z, hz, hzU, hzK⟩ := isPreconnected_connectedComponentIn U (bandArc f r)ᶜ hUo
      (hf.isCompact_bandArc hr hr3).isClosed.isOpen_compl hcover
      ⟨e, mem_connectedComponentIn (hIK he1), (crossingAngle (7 / 8), 7 / 8),
        show |(7 / 8 : ℝ)| < 1 by norm_num, rfl⟩ ⟨y, hy, hyK⟩
    obtain ⟨a, ha, rfl⟩ := hUI ⟨hzU, (hsub hz).1⟩
    exact hzK (mem_image_of_mem _ (Ioo_subset_Icc_self ha))
  have hIB : I ⊆ bandSet f r 1 := by
    rintro _ ⟨a, ha, rfl⟩
    exact bandMap_mem_bandSet f r (q := (crossingAngle a, a)) (abs_lt.2 ha).le
  obtain ⟨c, L, Φ, O, hΦ, hΦc, hcol, htw, hLc, hcB, hΦB, hfree, hpts, hE⟩ :=
    exists_layout_through D T hchart hgerm (B := bandSet f r (13 / 16))
      (hf.isCompact_bandSet hr (hs (by norm_num))).isClosed hint
      (fun p => (hdisc p).mono_right (by
        rintro _ ⟨q, hq, rfl⟩
        exact mem_image_of_mem _ ⟨hq.1, hq.2.trans (by norm_num)⟩))
      (disjoint_left.2 fun y ⟨q, hq, hy⟩ h =>
        hJ q (hq.2.trans_lt (by norm_num)) (hy.symm ▸ h))
      (E₀ := {e}) subsingleton_singleton
      (singleton_subset_iff.2 ⟨(hIK he1).1, by
        rintro ((⟨q, hq, hq'⟩ | h) | h)
        · obtain ⟨h', -⟩ := (hf.bandMap_eq_iff hr (q' := (crossingAngle (7 / 8), 7 / 8))
            (mul_abs_lt hr hr3 (hq.2.trans (by norm_num)))
            (mul_abs_lt hr hr3 (by norm_num : |(7 / 8 : ℝ)| ≤ 3))).1 hq'
          have := hq.2
          rw [show q.2 = 7 / 8 from h'] at this
          norm_num at this
        · exact (hIK he1).2 (Or.inl (Or.inl h))
        · exact (hIK he1).2 (Or.inl (Or.inr h))⟩)
      (singleton_subset_iff.2 (hf.bandMap_mem_interior hr (q := (crossingAngle (7 / 8), 7 / 8))
        (mul_abs_lt hr hr3 (by norm_num : |(7 / 8 : ℝ)| ≤ 3))))
      (by
        rintro _ rfl p
        rw [hcomp]
        exact ((hdisc p).mono_right hIB).symm)
  obtain ⟨i₀, hi₀, -, hout, honly⟩ := hE e rfl
  obtain ⟨i₁, hi₁⟩ := hpts (Or.inl hJ0)
  have hband' : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (bandMap f r q ∈ L.carrier ↔ |q.2| = 1 ∨ bandMap f r q ∈ bandArc f r) := fun q hq => by
    rw [hLc]
    exact hband q hq
  obtain ⟨σ, α, h₁, h₀, hmono, hsm, hder, hα0, hα1, hcurve, hother, hlow, hup⟩ :=
    hf.exists_bandSegment L hr hr3 hband' (fun i => (hfree i).2.1) hi₀ hi₁ hout
      fun i a ha hpt => L.injective_point ((honly i (by
        rw [hcomp, hpt]
        exact mem_image_of_mem _ (abs_lt.1 ha))).trans hi₀.symm)
  exact ⟨{
    width := r, width_pos := hr, width_mul := hr3, bulk_free := hbulk, collar := c,
    collar_free := hcB, layout := L, band := hband', free := hfree, chart := Φ, domain := O,
    chart_apart := hΦ, isFieldChart := hΦc, chart_free := hΦB, columns := hcol, twists := htw,
    seg := σ, height := α, lower_pt := h₁ ▸ hi₁, upper_pt := h₀ ▸ hi₀, height_mono := hmono,
    height_smooth := hsm, height_deriv := hder, height_zero := hα0, height_one := hα1,
    curve_seg := hcurve, curve_other := hother, cover_lower := hlow, cover_upper := hup }⟩

end DefectTQFT.FRS

end
