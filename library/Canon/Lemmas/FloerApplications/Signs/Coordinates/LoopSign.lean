/-
Coordinate frames give every loop of discs the same orientation.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.ChangePath
import Canon.Lemmas.FloerApplications.Signs.Coordinates.EdgePath
import Canon.Lemmas.FloerApplications.Signs.Coordinates.GaugeChange

/-!
# Orientations of loops in coordinate frames

Over a disc from a crossing of the tori to itself, which stands still at late times, the changes
between coordinate frames along the two edges are joined to constant ones.  So the orientation of
the operator for the complex structure is the same in all coordinate frames and for all normalised
systems of signs.

## Main results

* `FarFloer.Signs.isChangePath_of_edges`: paths along the two edges make one of the strip.
* `FarFloer.Signs.gaugeSign_eq_of_isCoordinateFrame`: the orientation over a loop.
* `FarFloer.Signs.orientationSign_eq_of_isCoordinateFrame`: the same for tamed paths.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section Edges

variable {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}

/-- Two paths of changes along lines make a path of changes of the strip that is the one on the left
edge and the other on the right. -/
theorem isChangePath_of_edges (hA : ContDiffOn ℝ ∞ A (Icc 0 1 ×ˢ univ))
    (hAr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsRealMap (A (u, t))) (hA0 : ∀ t, A (0, t) = 1)
    (hAR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ |t| → A (u, t) = 1)
    (hB : ContDiffOn ℝ ∞ B (Icc 0 1 ×ˢ univ))
    (hBr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsRealMap (B (u, t))) (hB0 : ∀ t, B (0, t) = 1)
    (hBR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ |t| → B (u, t) = 1) :
    IsChangePath (fun q => B (q.1 * (1 - q.2.1), q.2.2) * A (q.1 * q.2.1, q.2.2)) R := by
  have h : ∀ {u s : ℝ}, u ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      u * (1 - s) ∈ Icc (0 : ℝ) 1 ∧ u * s ∈ Icc (0 : ℝ) 1 := fun hu hs =>
    ⟨⟨mul_nonneg hu.1 (sub_nonneg.2 hs.2), mul_le_one₀ hu.2 (sub_nonneg.2 hs.2)
      (sub_le_self _ hs.1)⟩, ⟨mul_nonneg hu.1 hs.1, mul_le_one₀ hu.2 hs.1 hs.2⟩⟩
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip,
      IsRealMap (B (u * (1 - p.1), p.2) * A (u * p.1, p.2)) := fun u hu p hp =>
    (hBr _ (h hu hp.1).1 _).mul (hAr _ (h hu hp.1).2 _)
  refine ⟨(hB.comp ((contDiff_fst.mul (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn fun q hq => ⟨(h hq.1 hq.2.1).1, mem_univ _⟩).mul
    (hA.comp ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn fun q hq => ⟨(h hq.1 hq.2.1).2, mem_univ _⟩),
    fun u hu p hp => (hr u hu p hp).isUnit, fun u hu p hp => (hr u hu p hp).commute,
    fun u hu p hp _ => (hr u hu p hp).mem_realVectors, fun u hu p hp hT => ?_, fun p hp => ?_⟩
  · simp only [hBR _ (h hu hp.1).1 _ hT.le, hAR _ (h hu hp.1).2 _ hT.le, mul_one]
  · simp only [zero_mul, hA0, hB0, mul_one]

end Edges

section Loop

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {F F' : FramedTori (d := d) Tα Tβ}
  {r : StripRep d X} {φ : WhitneyClass Tα Tβ x x} {k k' : ℤ} {R : ℝ}
  {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- At the time zero the change at a crossing is that of the frames along the second torus. -/
theorem frameβ_turnedChange (hx : x ∈ Tβ) (v : Fin d → ℂ) :
    F.frameβ x (turnedChange (F.angle x) (F'.angle x) (crossingChange F F' x) 0 v) =
      F'.frameβ x v := by
  have h0 : ∀ (θ : Fin d → ℝ) w, TR.endRotation θ 0 w = w := fun θ w => by
    ext j
    simp
  rw [turnedChange, crossingChange]
  simp only [mul_apply_eq_comp, h0]
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_frameβ (F := F) hx)) _

/-- At the time one the change at a crossing is that of the frames along the first torus. -/
theorem frameα_turnedChange (hx : x ∈ Tα ∩ Tβ) (v : Fin d → ℂ) :
    F.frameα x (turnedChange (F.angle x) (F'.angle x) (crossingChange F F' x) 1 v) =
      F'.frameα x v := by
  have h1 : ∀ w, TR.endRotation (F.angle x) 1 (TR.endRotation (-F.angle x) 1 w) = w := fun w => by
    rw [← mul_apply_eq_comp, ← endRotation_add]
    ext j
    simp
  rw [F.rotation x hx, F'.rotation x hx, turnedChange, crossingChange]
  simp only [mul_apply_eq_comp, h1]
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_frameβ (F := F) hx.2)) _

/-- A representative of a class from a crossing to itself that is static stands at the crossing. -/
theorem map_eq_of_isStaticBeyond [T2Space X] (hr : r.IsOver φ) (hst : r.IsStaticBeyond R) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : |R| ≤ |t|) : r.map (s, t) = x := by
  obtain ⟨u, hu, -, hmap⟩ := hr.1
  have h : ∀ p ∈ strip, r.map p = stripForm u p := fun p hp =>
    (hmap p hp).trans (diskExtension_stripPoint_eq u p)
  rw [h _ ⟨hs, mem_univ _⟩]
  rcases le_abs.1 ht with h' | h'
  · exact stripForm_eq_of_le hu h hst hs h'
  · exact stripForm_eq_of_le_neg hu h hst hs (by linarith)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hI : IsTamedPath Tα Tβ (complexPath d X))
  (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally) (hr : r.IsOver φ) (hG : IsGauge F r x x k G)
  (hG' : IsGauge F' r x x k' G') {f : StripBorder d}
  (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
    (stripForms d))
include hI hF hF' hr hG hG' hf

/-- The gauges of two framings have the same shift over a loop. -/
theorem shift_eq_of_loop [NeZero d] : k = k' := by
  have hx := F.isGeneric x (mem_inter_of_isOver hr).1
  have hx' := F'.isGeneric x (mem_inter_of_isOver hr).1
  have h := (hG.isModelFraming hI hF hr hf).index_eq hx (isGeneric_shiftEnd k hx)
    (hG.isPotential hr)
  have h' := (hG'.isModelFraming hI hF' hr hf).index_eq hx' (isGeneric_shiftEnd k' hx')
    (hG'.isPotential hr)
  rw [sum_floor_shiftEnd] at h h'
  obtain ⟨m, n, ψ, Q, M⟩ := f
  change (n : ℤ) - m = _ at h h'
  omega

end Loop

section Torus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} [NeZero d] {Tα Tβ : Set (SymmetricProductSpace S d)} {x : SymmetricProductSpace S d}
  {F F' : FramedTori (d := d) Tα Tβ} {r : StripRep d (SymmetricProductSpace S d)}
  {φ : WhitneyClass Tα Tβ x x} {k k' : ℤ} {R : ℝ}
  {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {sgn sgn' : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **Loops in coordinate frames.**  Over a loop of discs all coordinate frames and all normalised
systems of signs give the operator for the complex structure the same orientation. -/
theorem gaugeSign_eq_of_isCoordinateFrame (hs : IsSignSystem sgn) (hn : IsNormalised sgn)
    (hs' : IsSignSystem sgn') (hn' : IsNormalised sgn') (hα : IsCoordinateFrame Tα F.frameα)
    (hβ : IsCoordinateFrame Tβ F.frameβ) (hα' : IsCoordinateFrame Tα F'.frameα)
    (hβ' : IsCoordinateFrame Tβ F'.frameβ)
    (hI : IsTamedPath Tα Tβ (complexPath d (SymmetricProductSpace S d))) (hF : F.ExtendsLocally)
    (hF' : F'.ExtendsLocally) (hr : r.IsOver φ) (hst : r.IsStaticBeyond R)
    (hG : IsGauge F r x x k G) (hG' : IsGauge F' r x x k' G') {f : StripBorder d}
    (hf : f.IsFraming (r.operator (complexPath d (SymmetricProductSpace S d))) (stripSections d)
      (stripTargets d) (stripForms d)) :
    gaugeSign sgn' F' r x x k' G' f = gaugeSign sgn F r x x k G f := by
  obtain rfl := shift_eq_of_loop hI hF hF' hr hG hG' hf
  have hx := (mem_inter_of_isOver hr).1
  have hE := isRealChange_gaugeChange hr hG hG'
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => r.map (s, t) := fun s hs =>
    contMDiffOn_univ.1 ((contMDiffOn_map hr).comp (f := fun t : ℝ => (s, t))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t _ => ⟨hs, mem_univ _⟩)
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ fun t => gaugeChange G G' (s, t) := fun s hs =>
    contDiffOn_univ.1 (hE.contDiffOn.comp (f := fun t : ℝ => (s, t))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ => ⟨hs, mem_univ _⟩)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hlate : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |R| ≤ |t| → r.map (s, t) = r.map (s, |R|) :=
    fun s hs t ht => (map_eq_of_isStaticBeyond hr hst hs ht).trans
      (map_eq_of_isStaticBeyond hr hst hs (abs_abs R).ge).symm
  obtain ⟨A, hA, hAr, hA0, hAR, hA1⟩ := exists_edgePath hα hα' (hγ 1 h1)
    (fun t => (map_edge_mem hr t).1) (hlate 1 h1) (hN 1 h1)
    fun t v => (gaugeChange_edge hG hG' t v).2
  obtain ⟨B, hB, hBr, hB0, hBR, hB1⟩ := exists_edgePath hβ hβ' (hγ 0 h0)
    (fun t => (map_edge_mem hr t).2) (hlate 0 h0) (hN 0 h0)
    fun t v => (gaugeChange_edge hG hG' t v).1
  refine gaugeSign_eq_of_hasChangeSign hr hG hG' hI hF hf (hasChangeSign_one_of_path hs hn hs' hn'
    (F.isGeneric x hx) (F'.isGeneric x hx) (isUnit_crossingChange hx.2)
    (commute_crossingChange hx.2) hE (isChangePath_of_edges hA hAr hA0 hAR hB hBr hB0 hBR) ?_
    (hG.isPotential hr) (hG'.isPotential hr) (intertwines_gaugeChange hr hG hG'))
  rintro ⟨s, t⟩ hq (rfl | rfl)
  · simp only [sub_zero, mul_one, mul_zero, hA0, hB1]
    ext v : 1
    refine (F.bijective_β x hx.2).injective ?_
    have e := (gaugeChange_edge hG hG' |R| v).1
    rw [map_eq_of_isStaticBeyond hr hst h0 (abs_abs R).ge] at e
    exact e.trans (frameβ_turnedChange hx.2 v).symm
  · simp only [sub_self, mul_one, mul_zero, hB0, one_mul, hA1]
    ext v : 1
    refine (F.bijective_α x hx.1).injective ?_
    have e := (gaugeChange_edge hG hG' |R| v).2
    rw [map_eq_of_isStaticBeyond hr hst h1 (abs_abs R).ge] at e
    exact e.trans (frameα_turnedChange hx v).symm

/-- **Loops in coordinate frames.**  The same holds for the operators of all tamed paths. -/
theorem orientationSign_eq_of_isCoordinateFrame (hs : IsSignSystem sgn) (hn : IsNormalised sgn)
    (hs' : IsSignSystem sgn') (hn' : IsNormalised sgn') (hα : IsCoordinateFrame Tα F.frameα)
    (hβ : IsCoordinateFrame Tβ F.frameβ) (hα' : IsCoordinateFrame Tα F'.frameα)
    (hβ' : IsCoordinateFrame Tβ F'.frameβ) (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (hr : r.IsOver φ) (hst : r.IsStaticBeyond R)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : IsTamedPath Tα Tβ J)
    (b : StripBorder d) :
    orientationSign sgn' F' x x J r b = orientationSign sgn F x x J r b := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨k', G', hG', -⟩ := exists_gauge hF' hr
  obtain ⟨f, hf⟩ := hJ.complex.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  rw [orientationSign_eq hJ hF hr hs.isModelSign hG hf hσ,
    orientationSign_eq hJ hF' hr hs'.isModelSign hG' hf hσ, gaugeSign_eq_of_isCoordinateFrame hs hn
      hs' hn' hα hβ hα' hβ' hJ.complex hF hF' hr hst hG hG' hf]

end Torus

end FarFloer.Signs

end
