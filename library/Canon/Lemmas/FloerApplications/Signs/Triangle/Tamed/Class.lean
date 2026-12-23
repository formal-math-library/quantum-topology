/-
Tamed families of structures over the triangle.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Structure
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives

/-!
# Tamed families over the triangle

A family of almost complex structures over the triangle is tamed for three subsets when it is
smooth, at every point one form tames all its members, the tangent vectors of each of the
subsets being isotropic for it, and it does not depend on the time far out at the three ends.
Its members at the ends are then tamed paths for the pairs of subsets, and along any
representative, for whatever family that lies over its class, it reads in the frame as a smooth
field that is totally real on the edges.

## Main definitions

* `FarFloer.Signs.IsTamedTriangleFamily`: tamed families.

## Main results

* `FarFloer.Signs.IsTamedTriangleFamily.exists_endPaths`: the paths of the three ends.
* `FarFloer.Signs.frameStructure_eq_chart`: a family read in a frame, in a chart.
* `FarFloer.Signs.IsTamedTriangleFamily.contDiffOn_frameStructure`: smoothness in a frame.
* `FarFloer.Signs.IsTamedTriangleFamily.isUnit_edgeTest`: the edges.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip cornerPoint IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The family is smooth on the triangle, squares to `-1`, at every point one form tames all its
members, the tangent vectors of each of the three subsets being isotropic for it, and beyond some
time at each of the three ends it does not depend on the time of that end. -/
structure IsTamedTriangleFamily (Tα Tβ Tγ : Set X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  /-- The coefficients are smooth in the point of the triangle and the coordinates together. -/
  contDiffOn : ∀ x₀ : X, ContDiffOn ℝ ∞
    (fun a : (ℝ × ℝ) × (Fin d → ℂ) => coefficients (fun _ => K (stripPoint a.1)) x₀ (0, a.2))
    (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
  /-- The members are almost complex structures. -/
  sq : ∀ p ∈ triangleStrip, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
    K (stripPoint p) q (K (stripPoint p) q w) = -w
  /-- At every point one form tames the members, the three subsets being isotropic. -/
  tamed : ∀ q : X, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧
    (∀ p ∈ triangleStrip, ∀ w : Fin d → ℂ, w ≠ 0 →
      0 < β w (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q w)) ∧
    ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), q ∈ T →
      ∀ u ∈ tangentVectors T q, ∀ w ∈ tangentVectors T q, β u w = 0
  /-- Far out at the three ends the family is constant in time. -/
  static : ∃ R : ℝ, 1 ≤ R ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R,
    K (stripPoint (s, t)) = K (stripPoint (s, -R)) ∧
      K (stripPoint (s, -t)) = K (stripPoint (s, R)) ∧
      K (stripPoint (cornerPoint (s, t))) = K (stripPoint (cornerPoint (s, -R)))

variable {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- A family read in the frame is its coefficient in a chart, conjugated by the frame read
there. -/
theorem frameStructure_eq_chart (hr : IsOverTriangle r K₀ ψ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    {z : X} (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContactIndependence.frameStructure r K p = Ring.inverse (r.frameInChart z p) *
      coefficients (fun _ => K (stripPoint p)) z (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)) *
        r.frameInChart z p := by
  obtain ⟨Tδ, w, ι, φ, hι, hev, -, -⟩ := exists_window hr hp
  have hq : ι p = p := hev.self_of_nhds
  have h := lead_eq_chart (J := fun _ => K (stripPoint p)) hι hp.1 (z := z)
    (show r.map (ι p) ∈ _ by rw [hq]; exact hz)
  rw [show lead (reparam r ι) (fun _ => K (stripPoint p)) p =
      ContactIndependence.frameStructure r K p by
    show (r.coframe (ι p)).comp (_ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = _
    rw [hq]
    show (r.coframe p).comp ((K (stripPoint p) (r.map (ι p)) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame (ι p))) = _
    rw [hq]
    rfl] at h
  rw [h, show (reparam r ι).frameInChart z p = r.frameInChart z p by
    show chartDeriv z (r.map (ι p)) ∘L r.frame (ι p) = _
    rw [hq]
    rfl, show (reparam r ι).map p = r.map p from congrArg r.map hq]
  rfl

namespace IsTamedTriangleFamily

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The form at a point tames every member there. -/
theorem exists_form (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (q : X) :
    ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      (∀ p ∈ triangleStrip, IsTamedBy β (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q)) ∧
      ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), q ∈ T →
        ∀ u ∈ tangentVectors T q, ∀ w ∈ tangentVectors T q, β u w = 0 := by
  obtain ⟨β, hβ, hpos, hiso⟩ := hK.tamed q
  exact ⟨β, fun p hp => ⟨hβ, ContinuousLinearMap.ext fun w => hK.sq p hp q w, hpos p hp⟩, hiso⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The members are in the domain of scaling. -/
theorem isUnit (hK : IsTamedTriangleFamily Tα Tβ Tγ K) {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (q : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsUnit (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q + Scaling.mulI (Fin d → ℂ)) ∧
      IsUnit (1 + t • Scaling.deviation (GLUB.flatPath (fun _ => K (stripPoint p)) 0 q)) := by
  obtain ⟨β, hβ, -⟩ := hK.exists_form q
  exact (hβ p hp).isUnit ht

/-- Along a smooth curve in the triangle the members form a tamed path for any two of the three
subsets. -/
theorem isTamedPath_comp (hK : IsTamedTriangleFamily Tα Tβ Tγ K) {γ : ℝ → ℝ × ℝ}
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) triangleStrip) {T T' : Set X}
    (hT : T ∈ ({Tα, Tβ, Tγ} : Set (Set X))) (hT' : T' ∈ ({Tα, Tβ, Tγ} : Set (Set X))) :
    IsTamedPath T T' fun s => K (stripPoint (γ s)) := by
  refine ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2
    ⟨fun s hs q w => hK.sq (γ s) (hm hs) q w, fun z => ?_⟩, fun q => ?_⟩
  · exact ((hK.contDiffOn z).comp
      (f := fun a : ℝ × (Fin d → ℂ) => (γ a.1, a.2))
      ((hγ.comp contDiff_fst.contDiffOn fun a ha => ha.1).prodMk contDiff_snd.contDiffOn)
      fun a ha => ⟨hm ha.1, ha.2⟩).congr fun a _ => rfl
  · obtain ⟨β, hβ, hpos, hiso⟩ := hK.tamed q
    exact ⟨β, hβ, fun s hs => hpos (γ s) (hm hs), hiso T hT, hiso T' hT'⟩

/-- **The paths of the three ends** are tamed for their pairs of subsets. -/
theorem exists_endPaths (hK : IsTamedTriangleFamily Tα Tβ Tγ K) :
    ∃ (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (R : ℝ), 1 ≤ R ∧
      IsTamedPath Tα Tβ Jab ∧ IsTamedPath Tβ Tγ Jbc ∧ IsTamedPath Tα Tγ Jac ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R, K (stripPoint (s, t)) = Jab s ∧
        K (stripPoint (s, -t)) = Jac s ∧ K (stripPoint (cornerPoint (s, t))) = Jbc s := by
  obtain ⟨R, hR, hs⟩ := hK.static
  have hline : ∀ t : ℝ, t ≠ 0 → MapsTo (fun s : ℝ => (s, t)) (Icc 0 1) triangleStrip :=
    fun t ht s hs => ⟨⟨hs, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  have hd : ∀ t : ℝ, ContDiffOn ℝ ∞ (fun s : ℝ => (s, t)) (Icc 0 1) := fun t =>
    (contDiff_id.prodMk contDiff_const).contDiffOn
  refine ⟨fun s => K (stripPoint (s, -R)), fun s => K (stripPoint (cornerPoint (s, -R))),
    fun s => K (stripPoint (s, R)), R, hR,
    hK.isTamedPath_comp (hd _) (hline _ (by linarith)) (by simp) (by simp),
    hK.isTamedPath_comp (γ := fun s => cornerPoint (s, -R))
      (contDiffOn_cornerPoint.comp (hd _) fun s _ => show (-R : ℝ) < 0 by linarith)
      (fun s hs => (cornerPoint_mem (show ((s, -R) : ℝ × ℝ) ∈ strip from ⟨hs, mem_univ _⟩)
        (show (-R : ℝ) < 0 by linarith)).1) (by simp) (by simp),
    hK.isTamedPath_comp (hd _) (hline _ (by linarith)) (by simp) (by simp), hs⟩

/-- The family read in the frame squares to minus one. -/
theorem frameStructure_mul_self (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K₀ ψ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    ContactIndependence.frameStructure r K p * ContactIndependence.frameStructure r K p = -1 := by
  ext w : 1
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    GLUB.flatPath (fun _ => K (stripPoint p)) 0 (r.map p)
  show r.coframe p (J (r.frame p (r.coframe p (J (r.frame p w))))) = -w
  rw [show r.frame p (r.coframe p (J (r.frame p w))) = J (r.frame p w) from
      DFunLike.congr_fun (hr.2.1 p hp).1 _,
    show J (J (r.frame p w)) = -r.frame p w from hK.sq p hp (r.map p) (r.frame p w), map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun (hr.2.1 p hp).2 w)

/-- **Smoothness in a frame.**  The family read in the frame is smooth on the triangle. -/
theorem contDiffOn_frameStructure (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K₀ ψ) :
    ContDiffOn ℝ ∞ (ContactIndependence.frameStructure r K) triangleStrip := by
  intro p hp
  set z := r.map p
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨Tδ, w, ι, φ, hι, hev, -, -⟩ := exists_window hr hp
  obtain ⟨hF, hmem⟩ := contDiffWithinAt_triangleFrameInChart hr hp hz
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart z q)) triangleStrip p :=
    (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z p))
      |>.comp_contDiffWithinAt p hF
  have hm : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map triangleStrip p := by
    refine ((contMDiffOn_map hι p hp.1).mono sdiff_subset).congr_of_eventuallyEq ?_
      (congrArg r.map hev.self_of_nhds).symm
    filter_upwards [nhdsWithin_le_nhds hev] with q hq
    exact (congrArg r.map hq).symm
  have hg : ContDiffWithinAt ℝ ∞
      (fun q : ℝ × ℝ => (q, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))) triangleStrip p :=
    contDiffWithinAt_id.prodMk (contMDiffWithinAt_iff_contDiffWithinAt.1
      (contMDiffAt_extChartAt.comp_contMDiffWithinAt p hm))
  have hC : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ => coefficients (fun _ => K (stripPoint q)) z
      (0, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))) triangleStrip p := by
    refine (hK.contDiffOn z _ ⟨hp, mem_extChartAt_target z⟩).comp_of_preimage_mem_nhdsWithin p
      hg ?_
    filter_upwards [hmem, self_mem_nhdsWithin] with q hq hqs
    exact ⟨hqs, (extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hq⟩
  refine ((hi.clm_comp hC).clm_comp hF).congr_of_eventuallyEq ?_ (frameStructure_eq_chart hr hp hz)
  filter_upwards [self_mem_nhdsWithin, hmem] with q hqt hqz
  exact frameStructure_eq_chart hr hqt hqz

/-- **The edges.**  On the edges the family read in the frame leaves no real vector real. -/
theorem isUnit_edgeTest (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K₀ ψ)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (he : p.1 = 0 ∨ p.1 = 1) :
    IsUnit (edgeTest (ContactIndependence.frameStructure r K p)) := by
  obtain ⟨β, hβ, hiso⟩ := hK.exists_form (r.map p)
  obtain ⟨T, hT, him⟩ : ∃ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)),
      r.frame p '' realVectors d = tangentVectors T (r.map p) := by
    obtain ⟨s, t⟩ := p
    rcases he with h | h <;> simp only at h <;> subst h
    · rcases lt_trichotomy t 0 with ht | ht | ht
      · exact ⟨Tβ, by simp, (hr.2.2.2.2.1 t).2.1 ht⟩
      · exact absurd (by rw [ht]; rfl) hp.2
      · exact ⟨Tγ, by simp, (hr.2.2.2.2.1 t).2.2 ht⟩
    · exact ⟨Tα, by simp, (hr.2.2.2.2.1 t).1⟩
  refine Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
  have hk : ∀ k, (w k).im = 0 ∧ (ContactIndependence.frameStructure r K p w k).im = 0 := fun k => by
    have e := congrFun hw k
    rw [edgeTest_apply] at e
    simpa [Complex.ext_iff] using e
  by_contra hne
  have hfw : r.frame p w ≠ 0 := fun h => hne (by
    have := congrArg (r.coframe p) h
    rwa [← ContinuousLinearMap.comp_apply, (hr.2.1 p hp).2, map_zero] at this)
  have hfJ : r.frame p (ContactIndependence.frameStructure r K p w) =
      GLUB.flatPath (fun _ => K (stripPoint p)) 0 (r.map p) (r.frame p w) :=
    DFunLike.congr_fun (hr.2.1 p hp).1 _
  refine ((hβ p hp).pos _ hfw).ne' ?_
  rw [← hfJ]
  exact hiso T hT (map_mem_of_image_eq him) _ (him ▸ mem_image_of_mem _ fun k => (hk k).1) _
    (him ▸ mem_image_of_mem _ fun k => (hk k).2)

end IsTamedTriangleFamily

end FarFloer.Signs
