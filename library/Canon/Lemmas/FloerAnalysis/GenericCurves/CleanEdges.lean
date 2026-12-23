/-
The curves of the moved discs are clean near the edges and the ends of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.BadPoints
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanPoint
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedCurve
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedTuples

/-!
# Clean curves near the edges

A holomorphic curve of unordered tuples is clean where the points of the tuples are different and
none of them is the marked point.  This is so on the tori of a diagram, so near the edges and the
ends of the strip for all discs near a given one.

## Main results

* `FloerAnalysis.GenericCurves.isCleanAt_of_nodup`: curves of different points.
* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_isCompact_isCleanAt`: the moved discs.
-/

open Complex.HadamardThreeLines Filter FloerAnalysis.TR HeegaardFloer Metric Set Topology
open FarFloer SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

/-- A holomorphic curve of tuples is clean where the points are different and none is `z`. -/
theorem isCleanAt_of_nodup {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {z : S} {v : ℂ → SymmetricProductSpace S d} {ζ₀ : ℂ}
    (hv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v ζ₀)
    (h : (points (appendPoint (v ζ₀, z))).Nodup) : IsCleanAt z v ζ₀ := by
  classical
  rw [points_appendPoint, Multiset.nodup_cons] at h
  intro p hp
  obtain ⟨r, hr, hc, q, t, hqt, hq, hqr, ht⟩ := exists_mem_onePoint h.2 hp (mem_chart_source ℂ p)
  obtain rfl : p = q := by
    rw [hqt, Multiset.mem_cons] at hp
    exact hp.resolve_right fun hp => (ht p hp (mem_chart_source ℂ p)).not_gt (by simpa using hr)
  have hne : ∀ x ∈ points (v ζ₀), x ∈ (chartAt ℂ p).source →
      ‖chartAt ℂ p x - chartAt ℂ p p‖ ≠ r := fun x hx hx' => by
    rw [hqt, Multiset.mem_cons] at hx
    obtain rfl | hx := hx
    · simpa using hr.ne
    · exact (ht x hx hx').ne'
  have hpoly : localPoly (chartAt ℂ p) (chartAt ℂ p p) r (v ζ₀) = fun w => w - chartAt ℂ p p :=
    funext fun w => by
      rw [localPoly, hqt, Multiset.map_cons, Multiset.prod_cons, if_pos ⟨hq, hqr⟩,
        Multiset.prod_eq_one fun x hx => ?_, mul_one]
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact if_neg fun h => h.2.not_gt (ht y hy h.1)
  obtain ⟨F, hF⟩ : ∃ F, HasFDerivAt (fun a : ℂ × ℂ =>
      localPoly (chartAt ℂ p) (chartAt ℂ p p) r (v a.1) a.2) F (ζ₀, chartAt ℂ p p) :=
    ⟨_, hasFDerivAt_localPoly_curve (IsManifold.chart_mem_maximalAtlas p) hc
      (chart_mem_atlas (Fin d → ℂ) (v ζ₀)) hv (mem_chart_source _ _) hne _⟩
  refine ⟨chartAt ℂ p, IsManifold.chart_mem_maximalAtlas p, chartAt ℂ p p, r, hc, hq, hqr, hne, F,
    hF, fun h0 => ?_, fun h' => (h.1 (h' ▸ hp)).elim⟩
  have h1 := hF.comp_hasDerivAt (chartAt ℂ p p)
    ((hasDerivAt_const (chartAt ℂ p p) ζ₀).prodMk (hasDerivAt_id _))
  have h2 : HasDerivAt (localPoly (chartAt ℂ p) (chartAt ℂ p p) r (v ζ₀)) 1 (chartAt ℂ p p) := by
    rw [hpoly]
    exact (hasDerivAt_id _).sub_const _
  have h3 := h1.unique h2
  rw [h0] at h3
  exact zero_ne_one h3

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf} (H : IsMovingFamily A φ Λ U Θ G)
  (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
  (hb : CurveFamily.IsCurveFamily b) {x y : D.Generator} {c : Parameters a b}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {z : D.Surface}
include H hΛ hφ ha hb

/-- **Near the edges and the ends** of the strip the curves of discs near a given one are clean. -/
theorem IsMovingFamily.exists_isCompact_isCleanAt (hz : z ∉ φ.source)
    (hz' : z ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) (hc : c ∈ U)
    (hu : IsWhitneyDisk (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u) :
    ∃ K ⊆ verticalStrip 0 1, IsCompact K ∧ ∀ᶠ o in 𝓝 (c, u), Based.TR.IsDisc A (G o.1) x y o.2 →
      ∀ ζ ∈ verticalStrip 0 1 \ K,
        IsCleanAt z (fun ζ => Θ o.1 (stripForm o.2 (ζ.re, ζ.im))) ζ := by
  obtain ⟨h, hh, -, -⟩ := hΛ.exists_diffeomorph hφ ha hb (mem_ball_zero_iff.1 (H.subset_ball hc))
  set Q : Set (SymmetricProductSpace D.Surface D.d) := {s | (points (appendPoint (s, z))).Nodup}
  have hQ : IsOpen Q := isOpen_setOf_nodup.preimage
    (continuous_appendPoint.comp (continuous_id.prodMk continuous_const))
  -- the tuples at the boundary of the disc
  have hbd (ζ : closedBall (0 : ℂ) 1) (hζ : ‖(ζ : ℂ)‖ = 1) : Θ c (u ζ) ∈ Q := by
    rcases le_total 0 (ζ : ℂ).re with hre | hre
    · have h1 := hu.2.2.1 ζ hζ hre
      have h2 : h z = z := (congrFun hh z).trans (if_neg hz)
      have h3 := nodup_appendPoint_of_mem_torus D.lower_disjoint (z := z)
        (fun i hi => hz' (.inl (mem_iUnion.2 ⟨i, hi⟩))) h1
      rw [H.lower c hc _ h1, ← hh]
      change (points (appendPoint (SymmetricProductSpace.map h (u ζ), z))).Nodup
      rw [points_appendPoint, points_map]
      rw [points_appendPoint] at h3
      simpa [h2] using h3.map h.injective
    · have h1 := hu.2.2.2 ζ hζ hre
      rw [H.upper c hc _ h1]
      exact nodup_appendPoint_of_mem_torus D.upper_disjoint
        (fun i hi => hz' (.inr (mem_iUnion.2 ⟨i, hi⟩))) h1
  -- the tuples near it, for all nearby discs
  have hcont : ContinuousOn (fun o : (Parameters a b × C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d)) × closedBall (0 : ℂ) 1 => Θ o.1.1 (o.1.2 o.2))
      ((U ×ˢ univ) ×ˢ univ) :=
    ContinuousOn.comp (t := U ×ˢ univ)
      (g := fun a : Parameters a b × SymmetricProductSpace D.Surface D.d => Θ a.1 a.2)
      H.contMDiffOn.continuousOn ((continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
          continuous_snd))).continuousOn fun o ho => ⟨ho.1.1, mem_univ _⟩
  obtain ⟨V, B, hV, hB, hcV, hsB, hVB⟩ := generalized_tube_lemma (s := {(c, u)})
    (t := {ζ : closedBall (0 : ℂ) 1 | ‖(ζ : ℂ)‖ = 1}) isCompact_singleton
    (isClosed_eq (by fun_prop) continuous_const).isCompact
    (hcont.isOpen_inter_preimage ((H.isOpen.prod isOpen_univ).prod isOpen_univ) hQ)
    (by
      rintro ⟨_, ζ⟩ ⟨rfl, hζ⟩
      exact ⟨⟨⟨hc, mem_univ _⟩, mem_univ _⟩, hbd ζ hζ⟩)
  have hlt (ζ : closedBall (0 : ℂ) 1) (hζ : ζ ∈ Bᶜ) : ‖(ζ : ℂ)‖ < 1 :=
    (mem_closedBall_zero_iff.1 ζ.2).lt_of_ne fun h => hζ (hsB h)
  refine ⟨(fun ζ : closedBall (0 : ℂ) 1 => stripInv ζ) '' Bᶜ, ?_, ?_, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact ⟨re_stripInv_pos (hlt ζ hζ), re_stripInv_lt_one (hlt ζ hζ)⟩
  · refine hB.isClosed_compl.isCompact.image_of_continuousOn fun ζ hζ => ?_
    have h1 : (ζ : ℂ) ≠ -Complex.I := fun h => (hlt ζ hζ).ne (by simp [h])
    exact (ContinuousAt.comp (f := Subtype.val) (StripDisc.contDiffAt_stripInv (n := 0) h1
      (.inr (im_halfPlanePoint_pos (hlt ζ hζ)).ne')).continuousAt
        continuousAt_subtype_val).continuousWithinAt
  · filter_upwards [hV.mem_nhds (hcV rfl)] with o ho ho' ζ hζ
    have hζ' : HeegaardFloer.stripMap ζ ∈ closedBall (0 : ℂ) 1 :=
      StripDisc.stripMap_mem_closedBall ⟨hζ.1.1.le, hζ.1.2.le⟩
    have hmem : (⟨HeegaardFloer.stripMap ζ, hζ'⟩ : closedBall (0 : ℂ) 1) ∈ B := by
      by_contra hn
      exact hζ.2 ⟨_, hn, stripInv_stripMap ⟨hζ.1.1.le, hζ.1.2.le⟩⟩
    obtain ⟨⟨⟨hoU, -⟩, -⟩, hoQ⟩ := hVB (mk_mem_prod ho hmem)
    have heq : o.2 ⟨HeegaardFloer.stripMap ζ, hζ'⟩ = stripForm o.2 (ζ.re, ζ.im) := by
      rw [stripForm, Complex.re_add_im, StripDisc.diskExtension_apply hζ']
    exact isCleanAt_of_nodup ((H.contMDiffAt_curve hoU ho'.2 hζ.1).mdifferentiableAt (by simp))
      (heq ▸ hoQ)

end FloerAnalysis.GenericCurves
