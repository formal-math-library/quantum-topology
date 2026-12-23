/-
The points of a smooth curve diagram form a topological curve diagram.
-/
import Canon.Bridge.Proofs.MarkedSkein.Charts
import Canon.Bridge.Proofs.MarkedSkein.PlaneCross
import Canon.Bridge.Proofs.MarkedSkein.PlaneStar
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxEnd
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxInner

/-!
# Images of smooth curve diagrams

A smooth transverse multicurve has, near an unmarked point, the shape of a line or of two
crossing lines in the centred coordinates, by the inverse function theorem, and near a marked
point that of a star of rays, by the straightening of regular germs.

## Main results

* `Canon.MarkedSurface.CurveDiagram.isCurveDiagram_image`: the points of a diagram form a curve
  diagram in the topological sense.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The parameter at distance `s` from the end `b`, into the arc. -/
def endInto (b : Bool) (s : ℝ) : ℝ := bif b then 1 - s else s

@[simp] lemma endInto_zero (b : Bool) : endInto b 0 = endParam b := by
  cases b <;> simp [endInto, endParam]

lemma endInto_mem_Icc (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    endInto b s ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact hs
  · exact ⟨by simp [endInto, hs.2], by simp [endInto, hs.1]⟩

lemma endInto_abs_sub (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    endInto b |t - endParam b| = t := by
  cases b
  · simp [endInto, endParam, abs_of_nonneg ht.1]
  · simp [endInto, endParam, abs_of_nonpos (sub_nonpos.2 ht.2)]

lemma contDiff_endInto (b : Bool) : ContDiff ℝ ∞ (endInto b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

lemma hasDerivWithinAt_endInto (b : Bool) (s : Set ℝ) :
    HasDerivWithinAt (endInto b) (bif b then (-1 : ℝ) else 1) s 0 := by
  cases b
  · exact (hasDerivAt_id _).hasDerivWithinAt
  · exact ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt

section Coordinates

variable {a : Bool} {c : ℝ → S.carrier} {x : S.carrier}

/-- A curve read in centred coordinates along a change of parameter is smooth. -/
lemma contDiffOn_complexCoords_comp_smooth
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s : Set ℝ}
    (hs : ∀ u ∈ s, φ u ∈ paramDomain a ∧ c (φ u) ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    ContDiffOn ℝ ∞ (fun u => complexCoords x (c (φ u))) s := by
  set κ := PlaneCoords.chart x (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  have hsrc : κ.source = (chartAt (EuclideanHalfSpace 2) x).source := by
    simp [κ, PlaneCoords.chart]
  have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun u => κ (c (φ u))) s :=
    κ.contMDiffOn_toFun.comp (hc.comp hφ.contMDiff.contMDiffOn fun u hu => (hs u hu).1)
      fun u hu => hsrc ▸ (hs u hu).2
  exact planeToComplex.contDiff.comp_contDiffOn h.contDiffOn

/-- A curve read in centred coordinates along a change of parameter is `C¹`. -/
lemma contDiffOn_complexCoords_comp (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s : Set ℝ}
    (hs : ∀ u ∈ s, φ u ∈ paramDomain a ∧ c (φ u) ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    ContDiffOn ℝ 1 (fun u => complexCoords x (c (φ u))) s :=
  (contDiffOn_complexCoords_comp_smooth hc hφ hs).of_le (by simp)

/-- The velocity of a curve in centred coordinates at a parameter of the centre. -/
lemma hasDerivWithinAt_complexCoords (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    {t : ℝ} (ht : t ∈ paramDomain a) (hx : c t = x) :
    HasDerivWithinAt (fun u => complexCoords x (c u))
      (planeToComplex (curveVelocityWithin S a c t)) (paramDomain a) t := by
  subst hx
  have h := PlaneCoords.hasDerivWithinAt_comp
    (κ := PlaneCoords.chart (c t) (ContinuousLinearEquiv.refl ℝ _)) hc ht
    (PlaneCoords.mem_chart_source _ _)
  rw [PlaneCoords.differential_chart] at h
  exact planeToComplex.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h

/-- The curve near an interior parameter, read in centred coordinates. -/
lemma hasDerivAt_strand (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    {t : ℝ} (ht : t ∈ paramDomain a) (hn : paramDomain a ∈ 𝓝 t) (hx : c t = x) :
    HasDerivAt (fun s => complexCoords x (c (t + s)))
      (planeToComplex (curveVelocityWithin S a c t)) 0 := by
  have h := (hasDerivWithinAt_complexCoords hc ht hx).hasDerivAt hn
  have h' : HasDerivAt (fun u => complexCoords x (c u))
      (planeToComplex (curveVelocityWithin S a c t)) (t + 0) := by rwa [add_zero]
  exact h'.comp_const_add t 0

end Coordinates

namespace CurveDiagram

variable (D : CurveDiagram S)

/-- The points of a diagram form a compact set. -/
lemma isCompact_image' : IsCompact D.image := by
  have h : D.image = ⋃ i, D.curve i '' Icc 0 1 := by
    refine iUnion_congr fun i => Subset.antisymm ?_
      (image_mono (D.Icc_subset_paramDomain i))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk, hmem⟩ := D.exists_shift_mem_Icc ht
    exact ⟨_, hmem, D.curve_add_of_isShift hk t⟩
  rw [h]
  exact isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
    ((D.isTransverse.continuousOn i).mono (D.Icc_subset_paramDomain i))

/-- The strand of a representative, read in coordinates centred at `x`. -/
def strandGerm (x : S.carrier) (r : Fin D.numCurves × ℝ) (s : ℝ) : ℂ :=
  complexCoords x (D.curve r.1 (r.2 + s))

/-- The parameters near an interior parameter are parameters. -/
lemma paramDomain_mem_nhds {i : Fin D.numCurves} {t : ℝ} (ht : t ∈ innerDomain (D.isArc i)) :
    paramDomain (D.isArc i) ∈ 𝓝 t := by
  cases hi : D.isArc i
  · exact univ_mem
  · rw [hi] at ht
    exact Icc_mem_nhds ht.1 ht.2

/-- Finitely many strands through `x` stay for short in a given neighbourhood of `x`. -/
lemma exists_strand_radius {x : S.carrier} {R : Finset (Fin D.numCurves × ℝ)}
    (hR : ∀ r ∈ R, r.2 ∈ innerDomain (D.isArc r.1) ∧ D.curve r.1 r.2 = x) {U : Set S.carrier}
    (hU : U ∈ 𝓝 x) :
    ∃ ρ > (0 : ℝ), ∀ r ∈ R, ∀ s : ℝ, |s| < ρ →
      r.2 + s ∈ paramDomain (D.isArc r.1) ∧ D.curve r.1 (r.2 + s) ∈ U := by
  have hrad : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ r ∈ R, ∀ s : ℝ, |s| < ρ →
      r.2 + s ∈ paramDomain (D.isArc r.1) ∧ D.curve r.1 (r.2 + s) ∈ U := by
    refine (eventually_all_finset R).2 fun r hr => ?_
    have hn := D.paramDomain_mem_nhds (hR r hr).1
    have h1 : ∀ᶠ t in 𝓝 r.2, t ∈ paramDomain (D.isArc r.1) ∧ D.curve r.1 t ∈ U :=
      Eventually.and hn (((D.isTransverse.continuousOn r.1).continuousAt hn)
        |>.preimage_mem_nhds ((hR r hr).2.symm ▸ hU))
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hρ] with ρ' hρ' s hs
    exact hρs (by rw [Real.dist_eq, add_sub_cancel_left]; exact hs.trans hρ'.2)
  obtain ⟨ρ, h, hρ⟩ := (hrad.and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ, h⟩

/-- The strand of a representative has the velocity of the curve. -/
lemma hasDerivAt_strandGerm {x : S.carrier} {r : Fin D.numCurves × ℝ}
    (hr : r.2 ∈ innerDomain (D.isArc r.1)) (hrx : D.curve r.1 r.2 = x) :
    HasDerivAt (D.strandGerm x r)
      (planeToComplex (curveVelocityWithin S (D.isArc r.1) (D.curve r.1) r.2)) 0 :=
  hasDerivAt_strand (D.isTransverse.2.1 r.1) (mem_of_mem_nhds (D.paramDomain_mem_nhds hr))
    (D.paramDomain_mem_nhds hr) hrx

/-- Near an unmarked point a diagram consists of short pieces of the strands there. -/
lemma eventually_exists_strand {x : S.carrier} {R : Finset (Fin D.numCurves × ℝ)}
    (hrep : ∀ i, ∀ t ∈ paramDomain (D.isArc i), D.curve i t = x →
      ∃ r ∈ R, ∃ k : ℤ, IsShift (D.isArc i) k ∧ r.1 = i ∧ r.2 = t + k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, y ∈ D.image → ∃ r ∈ R, ∃ s : ℝ, |s| < δ ∧ y = D.curve r.1 (r.2 + s) := by
  filter_upwards [D.eventually_exists_preimage x hδ] with y hy hyD
  obtain ⟨i, t, ht, hty⟩ := mem_iUnion.1 hyD
  obtain ⟨t', ht', ht'x, hlt⟩ := hy i t ht hty
  obtain ⟨r, hr, k, hk, hri, hrt⟩ := hrep i t' ht' ht'x
  refine ⟨r, hr, t - t', hlt, ?_⟩
  rw [hri, hrt, show t' + (k : ℝ) + (t - t') = t + k by ring, D.curve_add_of_isShift hk]
  exact hty.symm

/-- Representatives of one parameter give one strand. -/
lemma curve_add_eq_of_equiv {r r₀ : Fin D.numCurves × ℝ} (hr : r.2 ∈ innerDomain (D.isArc r.1))
    (hr₀ : r₀.2 ∈ innerDomain (D.isArc r₀.1)) (h1 : r.1 = r₀.1) {k : ℤ} (hk : r.2 = r₀.2 + k)
    (s : ℝ) : D.curve r.1 (r.2 + s) = D.curve r₀.1 (r₀.2 + s) := by
  have hsh : IsShift (D.isArc r₀.1) k := fun hi => by
    rw [h1, hi, hk] at hr
    rw [hi] at hr₀
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hr.2, hr₀.1]
    have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hr.1, hr₀.2]
    rw [Int.cast_lt] at h2 h3
    omega
  rw [h1, hk, add_right_comm, D.curve_add_of_isShift hsh]

/-- At an unmarked point the diagram is a line or, if it has crossings, two crossing lines. -/
lemma planarAt_line_or_cross {x : S.carrier} (hxD : x ∈ D.image) (hx : x ∉ S.marked) :
    _root_.MarkedSurface.PlanarAt D.image x {z | z.im = 0} ∨
      ¬ D.IsCrossingless ∧
        _root_.MarkedSurface.PlanarAt D.image x _root_.MarkedSurface.cross := by
  obtain ⟨-, hsm, hne, -, hinner, htr, -, -⟩ := D.isTransverse
  obtain ⟨R, hcard, hcard1, hR, hrep⟩ := D.exists_representatives hx
  obtain ⟨r₀, hr₀⟩ : ∃ r, r ∈ R := by
    obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hxD
    obtain ⟨r, hr, -⟩ := hrep i t ht hit
    exact ⟨r, hr⟩
  have hint : (𝓡∂ 2).IsInteriorPoint x := (hR r₀ hr₀).2 ▸ (hinner _ _ (hR r₀ hr₀).1).1
  obtain ⟨e, hxe, he0, hes, he⟩ := exists_planeChart hint
  obtain ⟨ρ, hρ, hρs⟩ := D.exists_strand_radius hR (e.open_source.mem_nhds hxe)
  have hcd : ∀ r ∈ R, ContDiffOn ℝ 1 (D.strandGerm x r) (Ioo (-ρ) ρ) := fun r hr =>
    contDiffOn_complexCoords_comp (hsm r.1) (contDiff_const.add contDiff_id) fun s hs =>
      ⟨(hρs r hr s (abs_lt.2 hs)).1, hes (hρs r hr s (abs_lt.2 hs)).2⟩
  have hder : ∀ r ∈ R, HasDerivAt (D.strandGerm x r)
      (planeToComplex (curveVelocityWithin S (D.isArc r.1) (D.curve r.1) r.2)) 0 := fun r hr =>
    D.hasDerivAt_strandGerm (hR r hr).1 (hR r hr).2
  have hα0 : ∀ r ∈ R, D.strandGerm x r 0 = 0 := fun r hr => by simp [strandGerm, (hR r hr).2]
  have hval : ∀ r ∈ R, ∀ s : ℝ, |s| < ρ →
      D.curve r.1 (r.2 + s) ∈ D.image ∩ e.source ∧
        e (D.curve r.1 (r.2 + s)) = D.strandGerm x r s :=
    fun r hr s hs => ⟨⟨mem_iUnion.2 ⟨r.1, _, (hρs r hr s hs).1, rfl⟩, (hρs r hr s hs).2⟩,
      he _ (hρs r hr s hs).2⟩
  by_cases hone : ∀ r ∈ R, r.1 = r₀.1 ∧ ∃ k : ℤ, r.2 = r₀.2 + k
  · left
    set v := planeToComplex (curveVelocityWithin S (D.isArc r₀.1) (D.curve r₀.1) r₀.2)
    have hv : v ≠ 0 := fun h => hne r₀.1 r₀.2
      (mem_of_mem_nhds (D.paramDomain_mem_nhds (hR r₀ hr₀).1))
      (planeToComplex.map_eq_zero_iff.1 h)
    have hind : LinearIndependent ℝ ![v, Complex.I * v] := by
      refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
      have hz : ((p : ℂ) + q * Complex.I) * v = 0 := by
        rw [Complex.real_smul, Complex.real_smul] at hpq
        linear_combination hpq
      have := (mul_eq_zero.1 hz).resolve_right hv
      exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩
    obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨv⟩ := exists_openPartialHomeomorph_cross hρ (hcd r₀ hr₀)
      (β := fun s : ℝ => s • (Complex.I * v)) (contDiff_id.smul contDiff_const).contDiffOn
      (hder r₀ hr₀) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Complex.I * v))
      (hα0 r₀ hr₀) (zero_smul _ _) hind
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 Ψ.open_source 0 hΨ
    refine planarAt_of_coords hxe he0 hΨ hΨ0 ?_ fun z ⟨hz, hzs⟩ => ?_
    · filter_upwards [D.eventually_exists_strand hrep (lt_min hδ hρ)] with y hy hyD
      obtain ⟨r, hr, s, hs, rfl⟩ := hy hyD
      obtain ⟨h1, k, hk⟩ := hone r hr
      have hs' : |s| < ρ := hs.trans_le (min_le_right _ _)
      refine ⟨s, ⟨Complex.ofReal_im s, hδs (by simpa using hs.trans_le (min_le_left _ _))⟩, ?_⟩
      rw [(hΨv s).1, (hval r hr s hs').2]
      simp only [strandGerm]
      rw [D.curve_add_eq_of_equiv (hR r hr).1 (hR r₀ hr₀).1 h1 hk]
    · have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl
        (by simpa using (show z.im = 0 from hz).symm)
      have hzρ : |z.re| < ρ :=
        (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 (hΨs hzs))
      refine ⟨_, (hval r₀ hr₀ z.re hzρ).1, ?_⟩
      rw [(hval r₀ hr₀ z.re hzρ).2, ← (hΨv z.re).1, hz']
  · right
    push Not at hone
    obtain ⟨r₁, hr₁, hr₁₀⟩ := hone
    have hne' : r₀ ≠ r₁ := fun h => hr₁₀ (h ▸ rfl) 0 (by simp [h])
    refine ⟨fun hD => hne' (Finset.card_le_one.1 (hcard1 hD) _ hr₀ _ hr₁), ?_⟩
    have hmem : ∀ r ∈ R, r = r₀ ∨ r = r₁ := fun r hr => by
      by_contra h
      push Not at h
      exact (Finset.two_lt_card_iff.2 ⟨r, r₀, r₁, hr, hr₀, hr₁, h.1, h.2, hne'⟩).not_ge hcard
    have hind := (htr r₀.1 r₁.1 r₀.2 (hR r₀ hr₀).1 r₁.2 (hR r₁ hr₁).1
      ((hR r₀ hr₀).2.trans (hR r₁ hr₁).2.symm)
      fun ⟨h1, k, hk⟩ => hr₁₀ h1.symm k hk)
    obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨv⟩ := exists_openPartialHomeomorph_cross hρ (hcd r₀ hr₀)
      (hcd r₁ hr₁) (hder r₀ hr₀) (hder r₁ hr₁) (hα0 r₀ hr₀) (hα0 r₁ hr₁)
      (v := planeToComplex (curveVelocityWithin S (D.isArc r₀.1) (D.curve r₀.1) r₀.2))
      (w := planeToComplex (curveVelocityWithin S (D.isArc r₁.1) (D.curve r₁.1) r₁.2))
      (LinearIndependent.pair_iff.2 fun p q h => LinearIndependent.pair_iff.1 hind p q
        (planeToComplex.injective (by simpa using h)))
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 Ψ.open_source 0 hΨ
    refine planarAt_of_coords hxe he0 hΨ hΨ0 ?_ fun z ⟨hz, hzs⟩ => ?_
    · filter_upwards [D.eventually_exists_strand hrep (lt_min hδ hρ)] with y hy hyD
      obtain ⟨r, hr, s, hs, rfl⟩ := hy hyD
      have hs' : |s| < ρ := hs.trans_le (min_le_right _ _)
      have hδ' : |s| < δ := hs.trans_le (min_le_left _ _)
      rw [(hval r hr s hs').2]
      rcases hmem r hr with rfl | rfl
      · exact ⟨s, ⟨.inr (Complex.ofReal_im s), hδs (by simpa using hδ')⟩, (hΨv s).1⟩
      · exact ⟨s * Complex.I, ⟨.inl (by simp), hδs (by simpa using hδ')⟩, (hΨv s).2⟩
    · have hzn := mem_ball_zero_iff.1 (hΨs hzs)
      rcases hz with hz | hz
      · have hz' : ((z.im : ℝ) : ℂ) * Complex.I = z := Complex.ext (by simp [hz]) (by simp)
        have hzρ := (Complex.abs_im_le_norm z).trans_lt hzn
        refine ⟨_, (hval r₁ hr₁ z.im hzρ).1, ?_⟩
        rw [(hval r₁ hr₁ z.im hzρ).2, ← (hΨv z.im).2, hz']
      · have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hz])
        have hzρ := (Complex.abs_re_le_norm z).trans_lt hzn
        refine ⟨_, (hval r₀ hr₀ z.re hzρ).1, ?_⟩
        rw [(hval r₀ hr₀ z.re hzρ).2, ← (hΨv z.re).1, hz']

/-- The germ of an end, read in coordinates centred at `x`. -/
def endGerm (x : S.carrier) (a : D.ends) (s : ℝ) : ℂ :=
  complexCoords x (D.curve a.1.1 (endInto a.1.2 s))

variable {D}

lemma endInto_mem_paramDomain (a : D.ends) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    endInto a.1.2 s ∈ paramDomain (D.isArc a.1.1) := by
  rw [isArc_of_mem_ends a]
  exact endInto_mem_Icc _ hs

lemma derivWithin_endGerm {x : S.carrier} {a : D.ends} (ha : D.endPoint a = x) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    derivWithin (D.endGerm x a) (Icc 0 τ) 0 = planeToComplex (D.endVec a) := by
  have h1 : HasDerivWithinAt (fun u => complexCoords x (D.curve a.1.1 u))
      (planeToComplex (curveVelocityWithin S true (D.curve a.1.1) (endParam a.1.2)))
      (Icc 0 1) (endInto a.1.2 0) := by
    rw [endInto_zero]
    refine hasDerivWithinAt_complexCoords (a := true) ?_ (endParam_mem_paramDomain _) ha
    have := D.isTransverse.2.1 a.1.1
    rwa [isArc_of_mem_ends a] at this
  have h2 := h1.scomp (0 : ℝ) (hasDerivWithinAt_endInto a.1.2 (Icc 0 τ)) fun s hs =>
    endInto_mem_Icc _ ⟨hs.1, hs.2.trans hτ.2⟩
  refine (h2.derivWithin (uniqueDiffOn_Icc hτ.1 0 (left_mem_Icc.2 hτ.1.le))).trans ?_
  rw [endVec, endVelocity, map_smul]

variable (D)

/-- For small parameters the ends at `x` stay in a given neighbourhood of `x`. -/
lemma exists_endGerm_radius (x : S.carrier) {U : Set S.carrier} (hU : U ∈ 𝓝 x) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ a : D.ends, D.endPoint a = x → ∀ s ∈ Icc (0 : ℝ) τ,
      D.curve a.1.1 (endInto a.1.2 s) ∈ U := by
  have h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ≤ 1 ∧ ∀ a : D.ends, D.endPoint a = x → ∀ s ∈ Icc (0 : ℝ) τ,
      D.curve a.1.1 (endInto a.1.2 s) ∈ U := by
    refine ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      (eventually_all.2 fun a => ?_)
    by_cases ha : D.endPoint a = x
    · have hc : ContinuousOn (fun s => D.curve a.1.1 (endInto a.1.2 s)) (Icc 0 1) :=
        (D.isTransverse.continuousOn _).comp
          (contDiff_endInto a.1.2).continuous.continuousOn
          fun s hs => endInto_mem_paramDomain a hs
      have hp := hc 0 (left_mem_Icc.2 zero_le_one)
      have h0 : D.curve a.1.1 (endInto a.1.2 0) = x := by rw [endInto_zero]; exact ha
      obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
        (hp.preimage_mem_nhdsWithin (h0.symm ▸ hU))
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with τ hτ _ s hs
      refine hεs ⟨?_, hs.1, hs.2.trans (hτ.2.le.trans (min_le_right _ _))⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt (hτ.2.trans_le (min_le_left _ _))
    · exact Eventually.of_forall fun _ h => absurd h ha
  obtain ⟨τ, ⟨h1, h2⟩, h0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨τ, ⟨h0, h1⟩, h2⟩

/-- Near a marked point a diagram consists of short pieces of the ends there. -/
lemma eventually_exists_end {x : S.carrier} (hx : x ∈ S.marked) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 x, y ∈ D.image → ∃ a : D.ends, D.endPoint a = x ∧
      ∃ s ∈ Icc (0 : ℝ) 1, s < δ ∧ y = D.curve a.1.1 (endInto a.1.2 s) := by
  filter_upwards [D.eventually_exists_preimage x hδ] with y hy hyD
  obtain ⟨i, t, ht, hty⟩ := mem_iUnion.1 hyD
  obtain ⟨t', ht', ht'x, hlt⟩ := hy i t ht hty
  obtain ⟨a, rfl, rfl, ha⟩ := exists_end_of_curve_eq hx ht' ht'x
  rw [isArc_of_mem_ends a] at ht
  refine ⟨a, ha, |t - endParam a.1.2|, ⟨abs_nonneg _, ?_⟩, hlt,
    by rw [endInto_abs_sub _ ht]; exact hty.symm⟩
  have h1 : t ∈ Icc (0 : ℝ) 1 := ht
  cases a.1.2 <;> simp only [endParam, cond_true, cond_false, abs_le] <;> constructor <;>
    linarith [h1.1, h1.2]

variable {D}

/-- The open ball is stable under a homeomorphism that is the identity outside it. -/
lemma norm_lt_iff_of_eq_id {Φ : ℂ ≃ₜ ℂ} {R : ℝ} (hΦ : ∀ z, R ≤ ‖z‖ → Φ z = z) (z : ℂ) :
    ‖Φ z‖ < R ↔ ‖z‖ < R := by
  constructor <;> intro h <;> by_contra h' <;> push Not at h'
  · rw [hΦ z h'] at h
    linarith
  · have h2 := hΦ (Φ z) h'
    rw [Φ.injective h2] at h'
    linarith

/-- At a marked point in the interior the diagram is a star. -/
lemma exists_star_interior {x : S.carrier} (hxD : x ∈ D.image) (hx : x ∈ S.marked)
    (hint : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      _root_.MarkedSurface.PlanarAt D.image x (_root_.MarkedSurface.star dirs) := by
  classical
  obtain ⟨e, hxe, he0, hes, he⟩ := exists_planeChart hint
  obtain ⟨τ, hτ, hτs⟩ := D.exists_endGerm_radius x (e.open_source.mem_nhds hxe)
  let G : {a : D.ends // D.endPoint a = x} → ℝ → ℂ := fun a => D.endGerm x a.1
  have hG : ∀ a, ContDiffOn ℝ 1 (G a) (Icc 0 τ) := fun a =>
    contDiffOn_complexCoords_comp (D.isTransverse.2.1 a.1.1.1)
      (contDiff_endInto a.1.1.2) fun s hs =>
        ⟨endInto_mem_paramDomain a.1 ⟨hs.1, hs.2.trans hτ.2⟩, hes (hτs a.1 a.2 s hs)⟩
  have hG0 : ∀ a, G a 0 = 0 := fun a => by
    show complexCoords x _ = 0
    rw [endInto_zero, show D.curve a.1.1.1 (endParam a.1.1.2) = x from a.2, complexCoords_self]
  obtain ⟨σ, hσ, R, hR, w, Φ, hwi, hw1, hΦ0, hΦout, -, hΦ⟩ :=
    exists_ray_straightening hτ.1 hG hG0
      (fun a => by
        rw [derivWithin_endGerm a.2 hτ]
        exact fun h => endVec_ne_zero a.1 (planeToComplex.map_eq_zero_iff.1 h))
      (fun a b hab r hr h => by
        rw [derivWithin_endGerm a.2 hτ, derivWithin_endGerm b.2 hτ, ← map_smul] at h
        refine D.isTransverse.2.2.2.2.2.2.2 a.1.1.1 b.1.1.1 (isArc_of_mem_ends _)
          (isArc_of_mem_ends _) a.1.1.2 b.1.1.2 (a.2.trans b.2.symm) ?_ r hr
          (planeToComplex.injective h)
        exact fun hab' => hab (Subtype.ext (Subtype.ext (Prod.ext hab'.1 hab'.2))))
  refine ⟨Finset.univ.image w, ?_,
    fun u hu => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu; exact hw1 a, ?_⟩
  · obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hxD
    obtain ⟨a, -, -, ha⟩ := exists_end_of_curve_eq hx ht hit
    exact ⟨w ⟨a, ha⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine planarAt_of_coords (Ψ := Φ.toOpenPartialHomeomorph.restrOpen (ball 0 R) isOpen_ball)
    hxe he0 ⟨mem_univ _, mem_ball_self hR⟩ hΦ0 ?_ fun z ⟨hz, _, hzR⟩ => ?_
  · have hsmall : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ ball (0 : ℂ) R :=
      Eventually.and (e.open_source.mem_nhds hxe)
        ((e.continuousAt hxe).preimage_mem_nhds (he0 ▸ ball_mem_nhds _ hR))
    filter_upwards [D.eventually_exists_end hx hσ.1, hsmall] with y hy hye hyD
    obtain ⟨a, ha, s, hs, hsσ, rfl⟩ := hy hyD
    have hball : Φ.symm (e (D.curve a.1.1 (endInto a.1.2 s))) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, ← norm_lt_iff_of_eq_id hΦout, Φ.apply_symm_apply]
      exact mem_ball_zero_iff.1 hye.2
    refine ⟨Φ.symm (e _), ⟨mem_star_iff.2 ⟨w ⟨a, ha⟩, Finset.mem_image_of_mem _
      (Finset.mem_univ _), (hΦ ⟨a, ha⟩ _ hball).1 ⟨s, ⟨hs.1, hsσ.le⟩, ?_⟩⟩, mem_univ _, hball⟩,
      Φ.apply_symm_apply _⟩
    rw [Φ.apply_symm_apply, he _ hye.1]
    rfl
  · obtain ⟨u, hu, hzu⟩ := mem_star_iff.1 hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨s, hs, hsz⟩ := (hΦ a z hzR).2 hzu
    have hsτ : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.trans hσ.2⟩
    refine ⟨_, ⟨mem_iUnion.2 ⟨a.1.1.1, _, endInto_mem_paramDomain a.1
      ⟨hs.1, hsτ.2.trans hτ.2⟩, rfl⟩, hτs a.1 a.2 s hsτ⟩, ?_⟩
    exact (he _ (hτs a.1 a.2 s hsτ)).trans hsz

/-- A homeomorphism of the plane which is the identity outside a disc about the origin and
carries the two real radii of it onto themselves preserves each open half of the plane. -/
lemma mul_im_pos_of_axis {Φ : ℂ ≃ₜ ℂ} {R : ℝ} (hR : 0 < R) (hΦ : ∀ z, R ≤ ‖z‖ → Φ z = z)
    (hax : ∀ z, ‖z‖ < R → ((Φ z).im = 0 ↔ z.im = 0)) {ε : ℝ} (hε : |ε| = 1) {z : ℂ}
    (hz : 0 < ε * z.im) : 0 < ε * (Φ z).im := by
  rcases le_or_gt R ‖z‖ with h | h
  · rwa [hΦ z h]
  set Ω : Set ℂ := ball 0 R ∩ {z | 0 < ε * z.im}
  set f : ℂ → ℝ := fun z => ε * (Φ z).im with hf
  have hfc : Continuous f := continuous_const.mul (Complex.continuous_im.comp Φ.continuous)
  have hconn : IsPreconnected Ω := ((convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (ε • Complex.imLm))).isPreconnected
  have hne : ∀ y ∈ Ω, f y ≠ 0 := fun y hy e => by
    have hε0 : ε ≠ 0 := fun e0 => by simp [e0] at hε
    have h2 := (hax y (mem_ball_zero_iff.1 hy.1)).1 ((mul_eq_zero.1 e).resolve_left hε0)
    have h3 : 0 < ε * y.im := hy.2
    simp [h2] at h3
  have hεsq : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have htop : 0 < f ((R : ℂ) * (ε * Complex.I)) := by
    rw [hf]
    show 0 < ε * (Φ ((R : ℂ) * (ε * Complex.I))).im
    rw [hΦ _ (by simp [hε, abs_of_pos hR])]
    have : ε * ((R : ℂ) * (ε * Complex.I)).im = R := by
      simp
      linear_combination R * hεsq
    rwa [this]
  have hev : ∀ᶠ (t : ℝ) in 𝓝[<] R, 0 < f ((t : ℂ) * (ε * Complex.I)) :=
    ((by fun_prop : Continuous fun t : ℝ => f ((t : ℂ) * (ε * Complex.I))).tendsto R
      |>.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds htop)
  obtain ⟨t, ht, ht0, htR⟩ := (hev.and (Ioo_mem_nhdsLT hR)).exists
  have htΩ : (t : ℂ) * (ε * Complex.I) ∈ Ω := by
    refine ⟨by simpa [hε, abs_of_pos ht0] using htR, ?_⟩
    show 0 < ε * ((t : ℂ) * (ε * Complex.I)).im
    have : ε * ((t : ℂ) * (ε * Complex.I)).im = t := by
      simp
      linear_combination t * hεsq
    rwa [this]
  by_contra hle
  obtain ⟨y, hy, hy0⟩ := hconn.intermediate_value ⟨mem_ball_zero_iff.2 h, hz⟩ htΩ
    hfc.continuousOn ⟨not_lt.1 hle, ht.le⟩
  exact hne y hy hy0

/-- At a marked point of the boundary the diagram is a star of inward rays. -/
lemma exists_star_boundary {x : S.carrier} (hxD : x ∈ D.image) (hx : x ∈ S.marked)
    (hint : ¬ (𝓡∂ 2).IsInteriorPoint x) :
    ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧ (∀ u ∈ dirs, 0 < u.im) ∧
      _root_.MarkedSurface.HalfPlanarAt D.image x (_root_.MarkedSurface.star dirs) := by
  classical
  obtain ⟨e, hxe, he0, hes, he⟩ := exists_halfChart hint
  obtain ⟨τ, hτ, hτs⟩ := D.exists_endGerm_radius x (e.open_source.mem_nhds hxe)
  let sgn : Bool → ℝ := fun b => bif b then 1 else -1
  let G : {a : D.ends // D.endPoint a = x} ⊕ Bool → ℝ → ℂ :=
    Sum.elim (fun a => D.endGerm x a.1) fun b s => ((sgn b * s : ℝ) : ℂ)
  have hG : ∀ i, ContDiffOn ℝ 1 (G i) (Icc 0 τ)
    | .inl a => contDiffOn_complexCoords_comp (D.isTransverse.2.1 a.1.1.1)
        (contDiff_endInto a.1.1.2) fun s hs =>
          ⟨endInto_mem_paramDomain a.1 ⟨hs.1, hs.2.trans hτ.2⟩, hes (hτs a.1 a.2 s hs)⟩
    | .inr b => (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hG0 : ∀ i, G i 0 = 0
    | .inl a => by
      show complexCoords x _ = 0
      rw [endInto_zero, show D.curve a.1.1.1 (endParam a.1.1.2) = x from a.2, complexCoords_self]
    | .inr b => by simp [G]
  have hd : ∀ b, derivWithin (G (.inr b)) (Icc 0 τ) 0 = ((sgn b : ℝ) : ℂ) := fun b => by
    refine (HasDerivAt.hasDerivWithinAt ?_).derivWithin
      (uniqueDiffOn_Icc hτ.1 0 (left_mem_Icc.2 hτ.1.le))
    simpa [G] using ((hasDerivAt_id (0 : ℝ)).const_mul (sgn b)).ofReal_comp
  have hup : ∀ a : {a : D.ends // D.endPoint a = x},
      0 < (derivWithin (G (.inl a)) (Icc 0 τ) 0).im := fun a => by
    refine lt_of_le_of_ne (ge_of_tendsto ((Complex.continuous_im.tendsto _).comp
      (tendsto_inv_smul_germ hτ.1 (hG (.inl a)) (hG0 _))) ?_) fun h => ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : (0 : ℝ) < t := ht
      simp only [Function.comp_apply, Complex.smul_im, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 ht.le) (im_complexCoords_nonneg hint _)
    · refine ((D.isTransverse.2.2.2.1 a.1.1.1 (isArc_of_mem_ends a.1) a.1.1.2).2 ?_) ?_
      · rw [show D.curve a.1.1.1 (endParam a.1.1.2) = x from a.2]
        exact ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_left hint
      · rw [← planeToComplex_im]
        show (planeToComplex (D.endVec a.1)).im = 0
        rw [← derivWithin_endGerm a.2 hτ]
        exact h.symm
  have hne : ∀ i, derivWithin (G i) (Icc 0 τ) 0 ≠ 0
    | .inl a => fun h => (hup a).ne' (by rw [h, Complex.zero_im])
    | .inr b => by rw [hd]; cases b <;> simp [sgn]
  obtain ⟨σ, hσ, R, hR, w, Φ, hwi, hw1, hΦ0, hΦout, hRσ, hΦ⟩ :=
    exists_ray_straightening hτ.1 hG hG0 hne (fun i j hij r hr h => by
      rcases i with a | a <;> rcases j with b | b
      · rw [show G (.inl a) = D.endGerm x a.1 from rfl, show G (.inl b) = D.endGerm x b.1 from rfl,
          derivWithin_endGerm a.2 hτ, derivWithin_endGerm b.2 hτ, ← map_smul] at h
        refine D.isTransverse.2.2.2.2.2.2.2 a.1.1.1 b.1.1.1 (isArc_of_mem_ends _)
          (isArc_of_mem_ends _) a.1.1.2 b.1.1.2 (a.2.trans b.2.symm) ?_ r hr
          (planeToComplex.injective h)
        exact fun hab' => hij (congrArg _ (Subtype.ext (Subtype.ext (Prod.ext hab'.1 hab'.2))))
      · exact (hup a).ne' (by rw [h, hd]; simp)
      · have h2 := congrArg Complex.im h
        rw [hd, Complex.smul_im, Complex.ofReal_im, smul_eq_mul] at h2
        exact (mul_pos hr (hup b)).ne h2
      · rw [hd, hd] at h
        have h2 := congrArg Complex.re h
        cases a <;> cases b <;> simp [sgn] at h2 hij ⊢ <;> linarith)
  have hRσ' : R ≤ σ := by
    simpa [G, sgn, abs_of_pos hσ.1] using hRσ (.inr true)
  have hsgn : ∀ b, sgn b = 1 ∨ sgn b = -1 := fun b => by cases b <;> simp [sgn]
  have hreal : ∀ b, ∀ z ∈ ball (0 : ℂ) R,
      ((Φ z).im = 0 ∧ 0 ≤ sgn b * (Φ z).re) ↔ z ∈ closedRay (w (.inr b)) := fun b z hz => by
    rw [← hΦ (.inr b) z hz]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨sgn b * (Φ z).re, ⟨h1, ?_⟩, ?_⟩
      · refine le_trans ?_ hRσ'
        calc sgn b * (Φ z).re ≤ |sgn b * (Φ z).re| := le_abs_self _
          _ ≤ ‖Φ z‖ := by rcases hsgn b with h | h <;> simp [h, Complex.abs_re_le_norm]
          _ ≤ R := ((norm_lt_iff_of_eq_id hΦout z).2 (mem_ball_zero_iff.1 hz)).le
      · refine Complex.ext ?_ ?_
        · rcases hsgn b with h | h <;> simp [G, h]
        · simpa [G] using h0.symm
    · rintro ⟨s, hs, e'⟩
      rw [← e']
      rcases hsgn b with h | h <;> simp [G, h, hs.1]
  have hwr : ∀ b, w (.inr b) = sgn b := fun b => by
    set u := w (.inr b)
    have hCc : IsClosed {t : ℝ | (Φ ((t : ℂ) * u)).im = 0 ∧ 0 ≤ sgn b * (Φ ((t : ℂ) * u)).re} :=
      (isClosed_eq (Complex.continuous_im.comp (Φ.continuous.comp
          (by fun_prop))) continuous_const).inter
        (isClosed_le continuous_const
          (continuous_const.mul (Complex.continuous_re.comp (Φ.continuous.comp (by fun_prop)))))
    have hmem := hCc.closure_subset_iff.2 (fun t (ht : t ∈ Ico (0 : ℝ) R) => (hreal b _
      (mem_ball_zero_iff.2 (by simpa [u, hw1, abs_of_nonneg ht.1] using ht.2))).2 ⟨t, ht.1, rfl⟩)
      (closure_Ico hR.ne ▸ right_mem_Icc.2 hR.le)
    rw [mem_ofPred_eq, hΦout _ (by simp [u, hw1, abs_of_pos hR])] at hmem
    have him : u.im = 0 := by simpa [hR.ne'] using hmem.1
    have hre : |u.re| = 1 := by rw [(Complex.abs_re_eq_norm).2 him, hw1]
    refine Complex.ext ?_ (by simpa using him)
    have h2 : 0 ≤ sgn b * (R * u.re) := by simpa using hmem.2
    rw [Complex.ofReal_re]
    rcases hsgn b with h | h <;> rcases abs_eq zero_le_one |>.1 hre with h' | h' <;>
      rw [h, h'] at h2 <;> linarith
  have hax : ∀ z, ‖z‖ < R → ((Φ z).im = 0 ↔ z.im = 0) := fun z hz => by
    constructor
    · intro h0
      obtain ⟨b, hb⟩ : ∃ b, 0 ≤ sgn b * (Φ z).re := by
        rcases le_total 0 (Φ z).re with h | h
        · exact ⟨true, by simpa [sgn] using h⟩
        · exact ⟨false, by simpa [sgn] using h⟩
      obtain ⟨t, -, rfl⟩ := (hreal b z (mem_ball_zero_iff.2 hz)).1 ⟨h0, hb⟩
      simp [hwr]
    · intro h0
      obtain ⟨b, hb⟩ : ∃ b, z ∈ closedRay (w (.inr b)) := by
        rcases le_total 0 z.re with h | h
        · exact ⟨true, z.re, h, Complex.ext (by simp [hwr, sgn]) (by simp [hwr, sgn, h0])⟩
        · exact ⟨false, -z.re, neg_nonneg.2 h,
            Complex.ext (by simp [hwr, sgn]) (by simp [hwr, sgn, h0])⟩
      exact ((hreal b z (mem_ball_zero_iff.2 hz)).2 hb).1
  have hhalf : ∀ z, z ∈ _root_.MarkedSurface.halfPlane ↔ Φ z ∈ _root_.MarkedSurface.halfPlane := by
    intro z
    show 0 ≤ z.im ↔ 0 ≤ (Φ z).im
    rcases le_or_gt R ‖z‖ with h | h
    · rw [hΦout z h]
    rcases lt_trichotomy z.im 0 with h0 | h0 | h0
    · have := mul_im_pos_of_axis hR hΦout hax (ε := -1) (by simp) (z := z) (by linarith)
      constructor <;> intro <;> linarith
    · rw [h0, (hax z h).2 h0]
    · have := mul_im_pos_of_axis hR hΦout hax (ε := 1) (by simp) (z := z) (by linarith)
      constructor <;> intro <;> linarith
  let Φh : _root_.MarkedSurface.halfPlane ≃ₜ _root_.MarkedSurface.halfPlane := Φ.subtype hhalf
  have hwim : ∀ a, 0 < (w (.inl a)).im := fun a => by
    set u := w (.inl a)
    have hz : ((R / 2 : ℝ) : ℂ) * u ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, hw1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hR).le]
      linarith
    obtain ⟨s, -, hs⟩ := (hΦ (.inl a) _ hz).2 ⟨R / 2, (half_pos hR).le, rfl⟩
    have hge : (((R / 2 : ℝ) : ℂ) * u) ∈ _root_.MarkedSurface.halfPlane :=
      (hhalf _).2 (hs ▸ im_complexCoords_nonneg hint _)
    have hge' : 0 ≤ u.im := by
      have h : 0 ≤ (((R / 2 : ℝ) : ℂ) * u).im := hge
      rw [Complex.im_ofReal_mul] at h
      exact nonneg_of_mul_nonneg_right h (half_pos hR)
    refine hge'.lt_of_ne fun h => ?_
    have hre : |u.re| = 1 := by rw [(Complex.abs_re_eq_norm).2 h.symm, hw1]
    rcases abs_eq zero_le_one |>.1 hre with h' | h'
    · exact absurd (hwi (show u = w (.inr true) from (hwr true).symm ▸
        Complex.ext (by simp [sgn, h']) (by simp [sgn, ← h]))) (by simp)
    · exact absurd (hwi (show u = w (.inr false) from (hwr false).symm ▸
        Complex.ext (by simp [sgn, h']) (by simp [sgn, ← h]))) (by simp)
  refine ⟨Finset.univ.image fun a => w (.inl a), ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hxD
    obtain ⟨a, -, -, ha⟩ := exists_end_of_curve_eq hx ht hit
    exact ⟨w (.inl ⟨a, ha⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · exact fun u hu => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu; exact hw1 _
  · exact fun u hu => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu; exact hwim a
  let z₀ : _root_.MarkedSurface.halfPlane := ⟨0, le_refl (0 : ℝ)⟩
  refine halfPlanarAt_of_coords (z₀ := z₀) (Ψ := Φh.toOpenPartialHomeomorph.restrOpen
    (Subtype.val ⁻¹' ball 0 R) (isOpen_ball.preimage continuous_subtype_val)) hxe rfl
    ⟨mem_univ _, mem_ball_self hR⟩ (Subtype.ext (hΦ0.trans he0.symm)) ?_
    fun z ⟨hz, _, hzR⟩ => ?_
  · have hsmall : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ (e y : ℂ) ∈ ball (0 : ℂ) R :=
      Eventually.and (e.open_source.mem_nhds hxe)
        ((continuous_subtype_val.continuousAt.comp (e.continuousAt hxe)).preimage_mem_nhds
          (show ball (0 : ℂ) R ∈ 𝓝 ((e x : ℂ)) from he0.symm ▸ ball_mem_nhds _ hR))
    filter_upwards [D.eventually_exists_end hx hσ.1, hsmall] with y hy hye hyD
    obtain ⟨a, ha, s, hs, hsσ, rfl⟩ := hy hyD
    set z := Φh.symm (e (D.curve a.1.1 (endInto a.1.2 s)))
    have hΦz : Φ (z : ℂ) = (e (D.curve a.1.1 (endInto a.1.2 s)) : ℂ) :=
      congrArg Subtype.val (Φh.apply_symm_apply _)
    have hball : (z : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, ← norm_lt_iff_of_eq_id hΦout, hΦz]
      exact mem_ball_zero_iff.1 hye.2
    refine ⟨z, ⟨mem_star_iff.2 ⟨w (.inl ⟨a, ha⟩), Finset.mem_image_of_mem _
      (Finset.mem_univ _), (hΦ (.inl ⟨a, ha⟩) _ hball).1 ⟨s, ⟨hs.1, hsσ.le⟩, ?_⟩⟩,
      mem_univ _, hball⟩, Φh.apply_symm_apply _⟩
    rw [hΦz, he _ hye.1]
    rfl
  · obtain ⟨u, hu, hzu⟩ := mem_star_iff.1 hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨s, hs, hsz⟩ := (hΦ (.inl a) _ hzR).2 hzu
    have hsτ : s ∈ Icc (0 : ℝ) τ := ⟨hs.1, hs.2.trans hσ.2⟩
    refine ⟨_, ⟨mem_iUnion.2 ⟨a.1.1.1, _, endInto_mem_paramDomain a.1
      ⟨hs.1, hsτ.2.trans hτ.2⟩, rfl⟩, hτs a.1 a.2 s hsτ⟩, Subtype.ext ?_⟩
    exact (he _ (hτs a.1 a.2 s hsτ)).trans hsz

/-- The points of a smooth diagram form a curve diagram. -/
theorem isCurveDiagram_image (D : CurveDiagram S) :
    _root_.MarkedSurface.IsCurveDiagram (S.marked : Set S.carrier) D.image where
  isCompact := D.isCompact_image'
  unmarked _ hp hM := (D.planarAt_line_or_cross hp hM).imp_right And.right
  marked p hp hM := by
    by_cases hint : (𝓡∂ 2).IsInteriorPoint p
    · obtain ⟨dirs, h1, h2, h3⟩ := exists_star_interior hp hM hint
      exact ⟨dirs, h1, h2, .inl h3⟩
    · obtain ⟨dirs, h1, h2, h3, h4⟩ := exists_star_boundary hp hM hint
      exact ⟨dirs, h1, h2, .inr ⟨h3, h4⟩⟩
  finite_marked := S.marked.finite_toSet.inter_of_right _

end CurveDiagram

end Canon.MarkedSurface
