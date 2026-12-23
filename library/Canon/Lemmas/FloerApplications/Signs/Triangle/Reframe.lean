/-
The change between two frames along one triangle.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.ContactIndependence.LinearizationFrameChange
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.FrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.OperatorLinear
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe.Basic

/-!
# Frames along a triangle

Two representatives over one class with one map differ by a field of invertible maps.  It is
smooth off the origin and has smooth limits at the three ends, so it carries the admitted
right-hand sides and unknowns to admitted ones.  For a family that is smooth on the triangle the
operators are continuous up to the edges, so where both representatives carry the linearised
equation the change of frame carries the one operator to the other, and framings to framings.

## Main results

* `FarFloer.Signs.reframe_mem_triangleTargets`, `FarFloer.Signs.reframe_mem_triangleSections`: the
  spaces are kept.
* `FarFloer.Signs.continuousOn_triangleOperator`: continuity up to the edges.
* `FarFloer.Signs.isFraming_reframe_of_intertwines`, `FarFloer.Signs.isFraming_reframe_triangle`:
  framings go to framings.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The change of frame is the composition of the inverse frame and the frame. -/
theorem frameChange_zero_eq {r r' : StripRep d X} :
    Orientation.frameChange r r' 0 = fun p => (r'.coframe p).comp (r.frame p) :=
  funext fun p => ContinuousLinearMap.ext fun w => by
    show r'.coframe p (r.frame (p.1, p.2 - 0) w) = r'.coframe p (r.frame p w)
    rw [sub_zero]

/-- The change of frame is smooth where both frames are. -/
theorem contDiffOn_frameChange_zero {r r' : StripRep d X} {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S)
    (hr' : IsFramedOn r' S) (hm : ∀ p ∈ S, r'.map p = r.map p) :
    ContDiffOn ℝ ∞ (Orientation.frameChange r r' 0) S := by
  rw [frameChange_zero_eq]
  exact contDiffOn_coframe_comp_frame hr hr' hm

/-- **A continuous field of endomorphisms read in the frame is continuous**: for `A` continuous
on `S` times the tangent bundle and `w` continuous, so is `coframe (A (frame w))`. -/
theorem continuousOn_coframe_apply {r : StripRep d X} {S : Set (ℝ × ℝ)} (hr : IsFramedOn r S)
    {A : ℝ × ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hA : ContinuousOn
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨a.2.1, A a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (S ×ˢ univ))
    {w : ℝ × ℝ → Fin d → ℂ} (hw : ContinuousOn w S) :
    ContinuousOn (fun p => r.coframe p (A p (r.map p) (r.frame p (w p)))) S := by
  intro p hp
  set z := r.map p with hz
  have hzs : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨hfic, hev⟩ := contDiffWithinAt_frameInChart hr hp hzs
  obtain ⟨u, hu⟩ := Orientation.frameInChart_inverse (hr.1 p hp) hzs
  have hT : ContinuousOn (fun q => (⟨r.map q, A q (r.map q) (r.frame q (w q))⟩ :
      TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) S :=
    hA.comp (continuousOn_id.prodMk (hr.2.continuousOn.comp (continuousOn_id.prodMk hw)
      fun q hq => ⟨hq, mem_univ _⟩)) fun q hq => ⟨hq, mem_univ _⟩
  have hsrc : (⟨r.map p, A p (r.map p) (r.frame p (w p))⟩ :
      TangentBundle 𝓘(ℝ, Fin d → ℂ) X) ∈
      (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).source := by
    rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
    rwa [extChartAt_source] at hzs
  have he := (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).continuousAt hsrc
  have h1 := (continuous_snd.continuousAt.comp he).comp_continuousWithinAt
    (f := fun q => (⟨r.map q, A q (r.map q) (r.frame q (w q))⟩ :
      TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (hT p hp)
  have hi : ContinuousWithinAt (fun q => Ring.inverse (r.frameInChart z q)) S p :=
    (hu ▸ (u.contDiffAt_ringInverse (n := ∞)).continuousAt :
      ContinuousAt Ring.inverse (r.frameInChart z p)).comp_continuousWithinAt
        hfic.continuousWithinAt
  refine (hi.clm_apply h1).congr_of_eventuallyEq ?_ (coframe_eq_inverse hr hp hzs _)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact coframe_eq_inverse hr hqs hq _

/-- **The change at an end.**  Where two frames along one map have limits, so has their change. -/
theorem exists_endLimit_frameChange {r r' : StripRep d X} {σ : ℤˣ} {z : X} {S : Set (ℝ × ℝ)}
    {N : ℝ} (hS : Orientation.endRegion σ N ⊆ S) (hr : IsFramedOn r S) (hr' : IsFramedOn r' S)
    (hm : ∀ p ∈ S, r'.map p = r.map p) (he : r.HasEnd z σ) (he' : r'.HasEnd z σ) :
    ∃ l, Orientation.EndLimit (Orientation.frameChange r r' 0) l σ := by
  obtain ⟨l, l₁, -, hls, ⟨N₁, hN₁⟩, -, hfl, -⟩ := he
  obtain ⟨l', l'₁, hinv', hls', ⟨N₂, hN₂⟩, -, hfl', -⟩ := he'
  set M := max N (max N₁ N₂)
  have hM : ∀ p ∈ Orientation.endRegion σ M, p ∈ S ∧
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
      r'.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun p hp => by
    have h : M < ((σ : ℤ) : ℝ) * p.2 := hp.2
    simp only [M, max_lt_iff] at h
    exact ⟨hS ⟨hp.1, h.1⟩, hN₁ p hp.1 h.2.1.le, hN₂ p hp.1 h.2.2.le⟩
  have hsub : Orientation.endRegion σ M ⊆ S := fun p hp => (hM p hp).1
  have h1 : Orientation.EndLimit (r.frameInChart z) l σ :=
    Orientation.endLimit_of_convergesAtEnd (R := M) (fun p hp =>
      ((contDiffWithinAt_frameInChart hr (hsub hp)
        (hM p hp).2.1).1).mono hsub) hls hfl
  have h2 : Orientation.EndLimit (r'.frameInChart z) l' σ :=
    Orientation.endLimit_of_convergesAtEnd (R := M) (fun p hp =>
      ((contDiffWithinAt_frameInChart hr' (hsub hp)
        (hM p hp).2.2).1).mono hsub) hls' hfl'
  exact ⟨_, ((h2.inverse fun s hs => ⟨⟨l' s, l'₁ s, (hinv' s hs).1, (hinv' s hs).2⟩, rfl⟩).mul
    h1).congr (T₀ := M + 1) fun p hp hT => by
      obtain ⟨hpS, -, hz'⟩ := hM p ⟨hp, show M < ((σ : ℤ) : ℝ) * p.2 from
          (lt_add_of_pos_right _ zero_lt_one).trans_le hT⟩
      rw [frameChange_zero_eq]
      ext1 w
      rw [ContinuousLinearMap.comp_apply, coframe_eq_inverse hr' hpS hz',
        Orientation.trivializationAt_snd_eq hz', hm p hpS]
      rfl⟩

/-- **The limit at an end.**  A section that decays at an end still does so after a change
between two frames with limits there. -/
theorem convergesAtEnd_reframe {r r' : StripRep d X} {σ : ℤˣ} {z : X} {S : Set (ℝ × ℝ)} {N : ℝ}
    (hS : Orientation.endRegion σ N ⊆ S) (hr : IsFramedOn r S) (hr' : IsFramedOn r' S)
    (hm : ∀ p ∈ S, r'.map p = r.map p) (he : r.HasEnd z σ) (he' : r'.HasEnd z σ)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ S)
    (hd : ConvergesAtEnd ξ (fun _ => 0) σ) :
    ConvergesAtEnd (r.reframe r' 0 ξ) (fun _ => 0) σ := by
  obtain ⟨l, h3⟩ := exists_endLimit_frameChange hS hr hr' hm he he'
  have h4 : Orientation.EndLimit ξ (fun _ => 0) σ :=
    Orientation.endLimit_of_convergesAtEnd (hξ.mono hS) contDiffOn_const hd
  have h5 := (h3.prodMk h4).comp_contDiff
    (Φ := fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) => a.1 a.2)
    (contDiff_fst.clm_apply contDiff_snd)
  simp only [map_zero] at h5
  refine (h5.congr (T₀ := 0) fun p _ _ => ?_).convergesAtEnd
  show r'.coframe p (r.frame (p.1, p.2 - 0) (ξ (p.1, p.2 - 0))) =
    r'.coframe p (r.frame (p.1, p.2 - 0) (ξ p))
  rw [sub_zero, Prod.mk.eta]

variable {Tα Tβ Tγ : Set X} {x y v : X} {ψ ψ' : TriangleClass Tα Tβ Tγ x y v}
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- A representative over a class has a frame on the triangle. -/
theorem isFramedOn_triangle (hr : IsOverTriangle r K ψ) :
    IsFramedOn r ContactIndependence.triangleStrip :=
  ⟨hr.2.1, hr.2.2.1⟩

/-- The coordinates of the third end stay in the triangle deep in the end. -/
theorem cornerPoint_mem_of_endRegion {q : ℝ × ℝ} (hq : q ∈ Orientation.endRegion (-1) 1) :
    cornerPoint q ∈ ContactIndependence.triangleStrip ∧ q.2 < 0 := by
  have h := hq.2
  simp only [mem_ofPred_eq, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h
  exact ⟨(cornerPoint_mem hq.1 (show q.2 < 0 by linarith)).1, by linarith⟩

/-- At negative times the representative read at the third end is smooth. -/
theorem isFramedOn_cornerRep (hr : IsOverTriangle r K ψ) :
    IsFramedOn (cornerRep r K) (Orientation.endRegion (-1) 1) := by
  refine ⟨fun q hq => hr.2.1 _ (cornerPoint_mem_of_endRegion hq).1, ?_⟩
  have h1 : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (cornerPoint a.1, a.2))
      (Orientation.endRegion (-1) 1 ×ˢ univ) :=
    (contDiffOn_cornerPoint.comp contDiff_fst.contDiffOn
      fun a ha => (cornerPoint_mem_of_endRegion ha.1).2).prodMk contDiff_snd.contDiffOn
  exact hr.2.2.1.comp h1.contMDiffOn
    fun a ha => ⟨(cornerPoint_mem_of_endRegion ha.1).1, mem_univ _⟩

/-- **The change of frame keeps the admitted right-hand sides.** -/
theorem reframe_mem_triangleTargets (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ')
    (hm : ∀ p ∈ ContactIndependence.triangleStrip, r'.map p = r.map p) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ triangleTargets d) : r.reframe r' 0 ξ ∈ triangleTargets d := by
  obtain ⟨h0, hs, hl, hu, hc⟩ := hξ
  have e : r.reframe r' 0 ξ = fun p => Orientation.frameChange r r' 0 p (ξ p) := by
    funext p
    simp [Orientation.reframe_eq, stripShift]
  have hsm := isFramedOn_triangle hr
  have hsm' := isFramedOn_triangle hr'
  have hreg : ∀ σ : ℤˣ, Orientation.endRegion σ 0 ⊆ ContactIndependence.triangleStrip :=
    fun σ p hp => ⟨hp.1, fun h => by
      rw [mem_singleton_iff] at h
      have := hp.2
      simp [h] at this⟩
  refine ⟨fun p hp => by rw [e]; simp [h0 p hp],
    e ▸ (contDiffOn_frameChange_zero hsm hsm' hm).clm_apply hs,
    convergesAtEnd_reframe (hreg _) hsm hsm' hm hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 hs hl,
    convergesAtEnd_reframe (hreg _) hsm hsm' hm hr.2.2.2.2.2.2.1 hr'.2.2.2.2.2.2.1 hs hu, ?_⟩
  have h := convergesAtEnd_reframe (Subset.refl _) (isFramedOn_cornerRep hr)
    (isFramedOn_cornerRep hr')
    (fun q hq => hm _ (cornerPoint_mem_of_endRegion hq).1) hr.2.2.2.2.2.2.2 hr'.2.2.2.2.2.2.2
    (ξ := ξ ∘ cornerPoint)
    (hs.comp (contDiffOn_cornerPoint.mono fun q hq => (cornerPoint_mem_of_endRegion hq).2)
      fun q hq => (cornerPoint_mem_of_endRegion hq).1) hc
  convert h using 1
  funext q
  show r'.coframe (cornerPoint q) _ = r'.coframe (cornerPoint q) _
  simp only [Function.comp_apply, sub_zero, Prod.mk.eta]
  rfl

/-- **The change of frame keeps the admitted unknowns.** -/
theorem reframe_mem_triangleSections (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ')
    (hm : ∀ p ∈ ContactIndependence.triangleStrip, r'.map p = r.map p) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ξ ∈ triangleSections d) : r.reframe r' 0 ξ ∈ triangleSections d := by
  refine ⟨reframe_mem_triangleTargets hr hr' hm hξ.1, fun t => ?_⟩
  have key : ∀ q : ℝ × ℝ, q ∈ ContactIndependence.triangleStrip → ∀ T : Set X,
      r.frame q '' realVectors d = tangentVectors T (r.map q) →
      r'.frame q '' realVectors d = tangentVectors T (r'.map q) →
      ξ q ∈ realVectors d → r.reframe r' 0 ξ q ∈ realVectors d := by
    intro q hq T h h' hξq
    obtain ⟨w, hw, hwe⟩ : r.frame q (ξ q) ∈ r'.frame q '' realVectors d := by
      rw [h', hm q hq, ← h]
      exact mem_image_of_mem _ hξq
    show r'.coframe q (r.frame (q.1, q.2 - 0) (ξ (q.1, q.2 - 0))) ∈ realVectors d
    rw [sub_zero, Prod.mk.eta, ← hwe]
    have := DFunLike.congr_fun (hr'.2.1 q hq).2 w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rwa [this]
  have h1 : ((1 : ℝ), t) ∈ ContactIndependence.triangleStrip :=
    ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, fun h => by simp [Prod.ext_iff] at h⟩
  refine ⟨?_, key _ h1 Tα (hr.2.2.2.2.1 t).1 (hr'.2.2.2.2.1 t).1 (hξ.2 t).2⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact key _ ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, fun h => by
      simp [Prod.ext_iff, ht.ne] at h⟩
      Tβ ((hr.2.2.2.2.1 t).2.1 ht) ((hr'.2.2.2.2.1 t).2.1 ht) (hξ.2 t).1
  · rw [(reframe_mem_triangleTargets hr hr' hm hξ.1).1 ((0 : ℝ), (0 : ℝ)) fun h => h.2 rfl]
    exact fun _ => rfl
  · exact key _ ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, fun h => by
      simp [Prod.ext_iff, ht.ne'] at h⟩
      Tγ ((hr.2.2.2.2.1 t).2.2 ht) ((hr'.2.2.2.2.1 t).2.2 ht) (hξ.2 t).1

/-- The changes of frame in the two directions are inverse. -/
theorem reframe_reframe_triangle (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ')
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ∀ p ∉ ContactIndependence.triangleStrip, ξ p = 0) :
    r'.reframe r 0 (r.reframe r' 0 ξ) = ξ := by
  funext p
  simp only [StripRep.reframe, sub_zero, Prod.mk.eta]
  by_cases hp : p ∈ ContactIndependence.triangleStrip
  · have h1 := DFunLike.congr_fun (hr'.2.1 p hp).1 (r.frame p (ξ p))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [h1]
    exact DFunLike.congr_fun (hr.2.1 p hp).2 (ξ p)
  · simp [hξ p hp]

/-- **The operator is continuous up to the edges.** -/
theorem continuousOn_triangleOperator (hr : IsOverTriangle r K ψ) (hK : IsSmoothTriangleFamily K)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d) :
    ContinuousOn (triangleOperator r K ξ) ContactIndependence.triangleStrip := by
  set S := ContactIndependence.triangleStrip
  have hD : ContinuousOn (fderivWithin ℝ ξ HeegaardFloer.strip) S := fun p hp =>
    (((contDiffWithinAt_strip hξ.1.2.1 hp).fderivWithin_right Orientation.uniqueDiffOn_strip
      (m := 0) (by simp) hp.1).continuousWithinAt).mono sdiff_subset
  refine ContinuousOn.congr (f := fun p => triangleWeight p •
    (fderivWithin ℝ ξ HeegaardFloer.strip p (1, 0) + r.coframe p (K (stripPoint p) (r.map p)
      (r.frame p (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1)))) + r.potential p (ξ p)))
    ?_ (fun p hp => by simp only [triangleOperator, frameStructure, S, if_pos hp]; rfl)
  refine (Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg.rexp)).continuousOn.smul
    ((((hD.clm_apply continuousOn_const)).add ?_).add
      (hr.2.2.2.1.continuousOn.clm_apply hξ.1.2.1.continuousOn))
  exact continuousOn_coframe_apply (isFramedOn_triangle hr)
    (A := fun q => K (stripPoint q))
    (hK.continuousOn.comp ((continuousOn_stripPoint_triangle.1.comp continuousOn_fst
      fun a ha => ha.1).prodMk continuousOn_snd)
      fun a ha => ⟨continuousOn_stripPoint_triangle.2 ha.1, mem_univ _⟩)
    (hD.clm_apply continuousOn_const)

/-- **The change of frame carries the one linearised operator to the other.** -/
theorem triangleOperator_reframe_strip (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hK : IsSmoothTriangleFamily K)
    (hm : ∀ p ∈ ContactIndependence.triangleStrip, r'.map p = r.map p)
    (hl : IsTriangleLinearization r K) (hl' : IsTriangleLinearization r' K)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ triangleSections d) :
    ∀ p ∈ ContactIndependence.triangleStrip,
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p := by
  have hg := reframe_mem_triangleSections hr hr' hm hξ
  have e : r.reframe r' 0 (triangleOperator r K ξ) =
      fun p => Orientation.frameChange r r' 0 p (triangleOperator r K ξ p) := by
    funext p
    simp [Orientation.reframe_eq, stripShift]
  have hI : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ ContactIndependence.triangleStrip := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, fun h => hp.1.1.ne'
      (by rw [mem_singleton_iff.1 h]; rfl)⟩
  refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun p hp => ?_)
    (continuousOn_triangleOperator hr' hK hg)
    (e ▸ (contDiffOn_frameChange_zero (isFramedOn_triangle hr)
      (isFramedOn_triangle hr') hm).continuousOn.clm_apply (continuousOn_triangleOperator hr hK hξ))
    hI (sdiff_subset.trans Orientation.strip_subset_closure_interior)
  exact ContactIndependence.triangleOperator_reframe hr hr' hm hl hl' hξ hp

/-- **Intertwined operators have the same framings**: where the change of frame carries the one
operator to the other it carries framings to framings. -/
theorem isFraming_reframe_of_intertwines (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ p ∈ ContactIndependence.triangleStrip, r'.map p = r.map p)
    (hcomm : ∀ ξ ∈ triangleSections d, ∀ p ∈ ContactIndependence.triangleStrip,
      triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p)
    {b : StripBorder d}
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    (b.transport (r.reframe r' 0) (r'.reframe r 0)).IsFraming (triangleOperator r' K)
      (triangleSections d) (triangleTargets d) (triangleForms d) := by
  have hm' : ∀ p ∈ ContactIndependence.triangleStrip, r.map p = r'.map p :=
    fun p hp => (hm p hp).symm
  have hlin : ∀ ξ η : ℝ × ℝ → Fin d → ℂ, r'.reframe r 0 (ξ + η) =
      r'.reframe r 0 ξ + r'.reframe r 0 η := fun ξ η =>
    (Orientation.reframe_add_smul (r := r') (r' := r) (c := 0) ξ η 0).1
  have hop : ∀ ξ ∈ triangleSections d, triangleOperator r' K (r.reframe r' 0 ξ) =
      r.reframe r' 0 (triangleOperator r K ξ) := fun ξ hξ => funext fun p => by
    by_cases hp : p ∈ ContactIndependence.triangleStrip
    · exact hcomm ξ hξ p hp
    · simp [triangleOperator, StripRep.reframe, hp]
  obtain ⟨m, n, q₀, Q, M⟩ := b
  obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := hb
  refine ⟨fun j => reframe_mem_triangleTargets hr hr' hm (hψ j), fun i => ?_,
    fun u hu v hv => ?_, fun a u hu => ?_, fun f hf w => ?_⟩
  · obtain ⟨p, ℓ, hp, hq⟩ := hQ i
    refine ⟨p, ℓ.comp ((r.coframe p).comp (r'.frame p)), hp, ?_⟩
    funext u
    have := congrFun hq (r'.reframe r 0 u)
    simp only [StripRep.reframe, sub_zero, Prod.mk.eta] at this
    exact this
  · show Q (r'.reframe r 0 (u + v)) = Q (r'.reframe r 0 u) + Q (r'.reframe r 0 v)
    rw [hlin]
    exact hadd _ (reframe_mem_triangleSections hr' hr hm' hu) _
      (reframe_mem_triangleSections hr' hr hm' hv)
  · show Q (r'.reframe r 0 (a • u)) = a • Q (r'.reframe r 0 u)
    rw [(Orientation.reframe_add_smul (r := r') (r' := r) (c := 0) u u a).2]
    exact hsmul a _ (reframe_mem_triangleSections hr' hr hm' hu)
  · have hf' := reframe_mem_triangleTargets hr' hr hm' hf
    obtain ⟨⟨ξ, q⟩, ⟨hξ, hξe⟩, huniq⟩ := hsol (r'.reframe r 0 f) hf' w
    have hsum : ∀ q' : Fin m → ℝ, r.reframe r' 0 (∑ j, q' j • q₀ j) =
        ∑ j, q' j • r.reframe r' 0 (q₀ j) := fun q' => by
      funext p
      simp [StripRep.reframe, Finset.sum_apply, map_sum, map_smul]
    refine ⟨(r.reframe r' 0 ξ, q), ⟨reframe_mem_triangleSections hr hr' hm hξ, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · show triangleOperator r' K (r.reframe r' 0 ξ) + ∑ j, q j • r.reframe r' 0 (q₀ j) = f
        have h1 : triangleOperator r K ξ + ∑ j, q j • q₀ j = r'.reframe r 0 f :=
          congrArg Prod.fst hξe
        rw [hop ξ hξ, ← hsum,
          ← (Orientation.reframe_add_smul (r := r) (r' := r') (c := 0) _ _ 0).1, h1,
          reframe_reframe_triangle hr' hr hf.1]
      · show Q (r'.reframe r 0 (r.reframe r' 0 ξ)) + M.mulVec q = w
        rw [reframe_reframe_triangle hr hr' hξ.1.1]
        exact congrArg Prod.snd hξe
    · rintro ⟨η, q'⟩ ⟨hη, hηe⟩
      have hη' := reframe_mem_triangleSections hr' hr hm' hη
      have h := huniq (r'.reframe r 0 η, q') ⟨hη', Prod.ext ?_ ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        simp only at h1 h2
        rw [h2, ← h1, reframe_reframe_triangle hr' hr hη.1.1]
      · show triangleOperator r K (r'.reframe r 0 η) + ∑ j, q' j • q₀ j = r'.reframe r 0 f
        have h1 : triangleOperator r' K η + ∑ j, q' j • r.reframe r' 0 (q₀ j) = f :=
          congrArg Prod.fst hηe
        rw [← h1, hlin]
        congr 1
        · have hev := hop _ hη'
          rw [reframe_reframe_triangle hr' hr hη.1.1] at hev
          rw [hev, reframe_reframe_triangle hr hr' fun p hp => by simp [triangleOperator, hp]]
        · refine ((congrArg (r'.reframe r 0) (hsum q')).symm.trans ?_).symm
          refine reframe_reframe_triangle hr hr' fun p hp => ?_
          simp only [Finset.sum_apply, Pi.smul_apply]
          exact Finset.sum_eq_zero fun j _ => by
            rw [show q₀ j p = 0 from (hψ j).1 p hp, smul_zero]
      · show Q (r'.reframe r 0 η) + M.mulVec q' = w
        exact congrArg Prod.snd hηe

/-- **The change of frame carries a framing to a framing.** -/
theorem isFraming_reframe_triangle (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hK : IsSmoothTriangleFamily K)
    (hm : ∀ p ∈ ContactIndependence.triangleStrip, r'.map p = r.map p)
    (hl : IsTriangleLinearization r K) (hl' : IsTriangleLinearization r' K) {b : StripBorder d}
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    (b.transport (r.reframe r' 0) (r'.reframe r 0)).IsFraming (triangleOperator r' K)
      (triangleSections d) (triangleTargets d) (triangleForms d) :=
  isFraming_reframe_of_intertwines hr hr' hm
    (fun _ hξ => triangleOperator_reframe_strip hr hr' hK hm hl hl' hξ) hb

end FarFloer.Signs
