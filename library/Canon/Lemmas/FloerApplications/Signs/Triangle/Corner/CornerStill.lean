/-
A frame that stands still at the middle vertex.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.FlatFrame
import Canon.Lemmas.FloerApplications.Signs.StillRep
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends

/-!
# Standing still at the middle vertex

A representative whose map is the vertex deep at the middle end, and whose frame depends there only
on the abscissa at the puncture, is given there the frame of the mixed abscissa, and the potential
that is the derivative of this frame in the equation.  On the triangle its operator is the given
one read in the new frame, and deep in the turned coordinates of the middle end it does not depend
on the time.

## Main definitions

* `FarFloer.Signs.IsCornerFlat`: the hypotheses on the representative.
* `FarFloer.Signs.cornerStill`: the representative with the new frame.

## Main results

* `FarFloer.Signs.triangleOperator_cornerStill`: the operators correspond.
* `FarFloer.Signs.isOverTriangle_cornerStill`: it lies over the same class.
* `FarFloer.Signs.cornerStill_static`: it stands still.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (frameStructure triangleOperator cornerRep cornerPoint
  cornerDerivative scaleBy IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {N : ℝ} {y : X} {p : ℝ × ℝ}

/-- Below the level `-N` at the middle vertex the map is `y`, the frame depends only on the
abscissa at the puncture, the potential is its derivative in the equation, and the structures at
`y` read in the frame square to minus one and are smooth on the triangle. -/
structure IsCornerFlat (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (y : X)
    (N : ℝ) : Prop where
  one_le : 1 ≤ N
  map_eq : ∀ p ∈ cornerZone N, r.map p = y
  frame_eq : ∀ p ∈ cornerZone N, r.frame p = r.frame (levelPoint N (cornerCoord p).1)
  potential_eq : ∀ p ∈ cornerZone N, ∀ w, r.frame p (r.potential p w) =
    fderivWithin ℝ r.frame HeegaardFloer.strip p (1, 0) w +
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) y)
        (fderivWithin ℝ r.frame HeegaardFloer.strip p (0, 1) w)
  sq : ∀ p ∈ cornerZone N, ∀ w, frameStructure r K p (frameStructure r K p w) = -w
  contDiffOn_lead : ContDiffOn ℝ ∞ (frameStructure r K) (cornerZone N)

open Classical in
/-- The representative with the frame of the mixed abscissa below the level `-N`. -/
def cornerStill (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (N : ℝ) :
    StripRep d X :=
  (r.map,
    fun p => if p ∈ cornerZone N then r.frame (levelPoint N (mixedAbscissa N p)) else r.frame p,
    fun p => if p ∈ cornerZone N then r.coframe (levelPoint N (mixedAbscissa N p))
      else r.coframe p,
    fun p => if p ∈ cornerZone N then (r.coframe (levelPoint N (mixedAbscissa N p))).comp
        (fderivWithin ℝ (fun a => r.frame (levelPoint N (mixedAbscissa N a)))
            HeegaardFloer.strip p (1, 0) +
          (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) (r.map p)).comp
            (fderivWithin ℝ (fun a => r.frame (levelPoint N (mixedAbscissa N a)))
              HeegaardFloer.strip p (0, 1)))
      else r.potential p)

/-- The map is kept. -/
theorem map_cornerStill (p : ℝ × ℝ) : (cornerStill r K N).map p = r.map p := rfl

/-- The frame in the zone. -/
theorem frame_cornerStill (hp : p ∈ cornerZone N) :
    (cornerStill r K N).frame p = r.frame (levelPoint N (mixedAbscissa N p)) :=
  if_pos hp

/-- Representatives that agree at a point have there one leading coefficient. -/
theorem frameStructure_eq_of_agreeAt (h : AgreeAt r' r p p) :
    frameStructure r' K p = frameStructure r K p := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  have key : ∀ a b : X, a = b → ∀ F G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      G.comp ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) a).comp F) =
        G.comp ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) b).comp F) := by
    rintro a _ rfl F G
    rfl
  unfold frameStructure
  rw [h₂, h₃]
  exact key _ _ h₁ _ _

/-- Off the zone nothing changes. -/
theorem cornerStill_of_notMem (hp : p ∉ cornerZone N) :
    AgreeAt (cornerStill r K N) r p p :=
  ⟨rfl, if_neg hp, if_neg hp, if_neg hp⟩

/-- Near a point of the zone the new frame is that of the mixed abscissa. -/
theorem frame_cornerStill_eventually (hp : p ∈ cornerZone N) :
    (cornerStill r K N).frame =ᶠ[𝓝[HeegaardFloer.strip] p]
      fun a => r.frame (levelPoint N (mixedAbscissa N a)) :=
  mem_of_superset (cornerZone_mem_nhdsWithin hp) fun _ ha => frame_cornerStill ha

/-- In the zone the potential is the derivative of the new frame in the equation. -/
theorem frame_potential_cornerStill (h : IsCornerFlat r K y N)
    (hfc : ∀ q ∈ FloerAnalysis.triangleStrip, ∀ v, r.frame q (r.coframe q v) = v)
    (hp : p ∈ cornerZone N) (w : Fin d → ℂ) :
    (cornerStill r K N).frame p ((cornerStill r K N).potential p w) =
      fderivWithin ℝ (cornerStill r K N).frame HeegaardFloer.strip p (1, 0) w +
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) y)
          (fderivWithin ℝ (cornerStill r K N).frame HeegaardFloer.strip p (0, 1) w) := by
  have hev := frame_cornerStill_eventually (r := r) (K := K) hp
  rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hp.1.1), frame_cornerStill hp,
    show (cornerStill r K N).potential p = _ from if_pos hp]
  simp only [ContinuousLinearMap.comp_apply,
    hfc _ (levelPoint_mem h.one_le (mixedAbscissa_mem h.one_le hp)).1.1, add_apply]
  rw [h.map_eq p hp]
  rfl

/-- Where the mixed abscissa is that at the puncture the frame is the old one. -/
theorem frame_cornerStill_eq (h : IsCornerFlat r K y N) (hp : p ∈ cornerZone N)
    (he : mixedAbscissa N p = (cornerCoord p).1) : (cornerStill r K N).frame p = r.frame p := by
  rw [frame_cornerStill hp, he, ← h.frame_eq p hp]

section Smooth

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- In the zone the frame is a smooth field of linear maps. -/
theorem contDiffOn_frame_zone (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip) :
    ContDiffOn ℝ ∞ r.frame (cornerZone N) := by
  have heq : ∀ q ∈ cornerZone N, r.frameInChart y q = r.frame q := by
    intro q hq
    have hm := h.map_eq q hq
    subst hm
    show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q))
      (r.map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame q) = _
    rw [mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := r.map q)]
    exact ContinuousLinearMap.id_comp _
  intro q hq
  exact ((contDiffWithinAt_frameInChart hr hq.1 (by
    rw [h.map_eq q hq]; exact mem_extChartAt_source y)).1.mono fun a ha => ha.1).congr
      (fun a ha => (heq a ha).symm) (heq q hq).symm

/-- The frame of the mixed abscissa is smooth. -/
theorem contDiffOn_frame_mixed (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip) :
    ContDiffOn ℝ ∞ (fun a => r.frame (levelPoint N (mixedAbscissa N a))) (cornerZone N) :=
  (contDiffOn_frame_zone h hr).comp (contDiffOn_levelPoint_mixed h.one_le)
    fun _ ha => (levelPoint_mem h.one_le (mixedAbscissa_mem h.one_le ha)).1

/-- Above the level `-N - 1` nothing changes. -/
theorem cornerStill_of_gt (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip)
    (hp : p ∈ FloerAnalysis.triangleStrip) (hlt : -(N + 1) < (cornerCoord p).2) :
    AgreeAt (cornerStill r K N) r p p := by
  by_cases hz : p ∈ cornerZone N
  swap; · exact cornerStill_of_notMem hz
  have hmix : ∀ a ∈ cornerZone N, -(N + 1) < (cornerCoord a).2 →
      mixedAbscissa N a = (cornerCoord a).1 := fun a _ ha => by
    simp [mixedAbscissa, Real.smoothTransition.zero_of_nonpos (by linarith :
      -(cornerCoord a).2 - N - 1 ≤ 0)]
  have hf := frame_cornerStill_eq (K := K) h hz (hmix p hz hlt)
  have hev : (cornerStill r K N).frame =ᶠ[𝓝[HeegaardFloer.strip] p] r.frame := by
    have hle : 𝓝[HeegaardFloer.strip] p ≤ 𝓝[FloerAnalysis.triangleStrip] p :=
      nhdsWithin_le_iff.2 (mem_of_superset (cornerZone_mem_nhdsWithin hz) fun _ ha => ha.1)
    filter_upwards [cornerZone_mem_nhdsWithin hz,
      ((continuousWithinAt_const (b := -(N + 1))).eventually_lt
        (contDiffOn_cornerCoord.continuousOn.snd p hp) hlt).filter_mono hle] with a ha hlt'
    exact frame_cornerStill_eq h ha (hmix a ha hlt')
  have hq : levelPoint N (mixedAbscissa N p) ∈ ContactIndependence.triangleStrip :=
    (levelPoint_mem h.one_le (mixedAbscissa_mem h.one_le hz)).1.1
  have hfr : r.frame (levelPoint N (mixedAbscissa N p)) = r.frame p :=
    (frame_cornerStill (K := K) hz).symm.trans hf
  refine ⟨rfl, hf, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [show (cornerStill r K N).coframe p = _ from if_pos hz]
    have := hr.coframe_frame hq (r.coframe p w)
    rwa [hfr, hr.frame_coframe hp] at this
  · refine ContinuousLinearMap.ext fun w => ?_
    have e := frame_potential_cornerStill h (fun q hq v => hr.frame_coframe hq v) hz w
    rw [hev.fderivWithin_eq hf, ← h.potential_eq p hz w, hf] at e
    have := congrArg (r.coframe p) e
    rwa [hr.coframe_frame hp, hr.coframe_frame hp] at this

/-- Off the zone, near a point of the triangle, nothing changes. -/
theorem cornerStill_eventually_agree (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip)
    (hp : p ∈ FloerAnalysis.triangleStrip) (hz : p ∉ cornerZone N) :
    ∀ᶠ a in 𝓝[HeegaardFloer.strip] p, AgreeAt (cornerStill r K N) r a a := by
  have hT : FloerAnalysis.triangleStrip ∈ 𝓝[HeegaardFloer.strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)
  have hge : -(N + 1) < (cornerCoord p).2 := by
    have : -N ≤ (cornerCoord p).2 := not_lt.1 fun hlt => hz ⟨hp, hlt⟩
    linarith
  filter_upwards [hT, ((continuousWithinAt_const (b := -(N + 1))).eventually_lt
      (contDiffOn_cornerCoord.continuousOn.snd p hp) hge).filter_mono
        (nhdsWithin_le_iff.2 hT)] with a ha hlt
  exact cornerStill_of_gt h hr ha hlt

/-- On the triangle the new frame and coframe are inverse. -/
theorem frame_coframe_cornerStill (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip)
    (hp : p ∈ ContactIndependence.triangleStrip) :
    ((cornerStill r K N).frame p).comp ((cornerStill r K N).coframe p) =
        ContinuousLinearMap.id ℝ _ ∧
      ((cornerStill r K N).coframe p).comp ((cornerStill r K N).frame p) =
        ContinuousLinearMap.id ℝ _ := by
  by_cases hz : p ∈ cornerZone N
  · rw [frame_cornerStill hz, show (cornerStill r K N).coframe p = _ from if_pos hz]
    exact hr.1 _ (levelPoint_mem h.one_le (mixedAbscissa_mem h.one_le hz)).1.1
  · obtain ⟨-, h2, h3, -⟩ := cornerStill_of_notMem (r := r) (K := K) hz
    rw [h2, h3]
    exact hr.1 p hp

/-- **The operators correspond**: on the triangle the new operator of the reframed field is the
old one reframed. -/
theorem triangleOperator_cornerStill (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hp : p ∈ ContactIndependence.triangleStrip)
    (hξ : DifferentiableWithinAt ℝ ξ HeegaardFloer.strip p) :
    triangleOperator (cornerStill r K N) K (r.reframe (cornerStill r K N) 0 ξ) p =
      r.reframe (cornerStill r K N) 0 (triangleOperator r K ξ) p := by
  set r' := cornerStill r K N
  have hre : ∀ (η : ℝ × ℝ → Fin d → ℂ) (a : ℝ × ℝ),
      r.reframe r' 0 η a = r'.coframe a (r.frame a (η a)) := fun η a => by
    simp [StripRep.reframe]
  have hinv' := frame_coframe_cornerStill (K := K) h hr hp
  by_cases hz : p ∈ cornerZone N
  · have hfd : DifferentiableWithinAt ℝ r.frame HeegaardFloer.strip p :=
      ((contDiffOn_frame_zone h hr p hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (cornerZone_mem_nhdsWithin hz)
    have hfd' : DifferentiableWithinAt ℝ r'.frame HeegaardFloer.strip p :=
      (((contDiffOn_frame_mixed h hr p hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (cornerZone_mem_nhdsWithin hz)).congr_of_eventuallyEq (frame_cornerStill_eventually hz)
          (frame_cornerStill hz)
    have hev : (fun a => r'.frame a (r.reframe r' 0 ξ a)) =ᶠ[𝓝[HeegaardFloer.strip] p]
        fun a => r.frame a (ξ a) := by
      filter_upwards [cornerZone_mem_nhdsWithin hz] with a ha
      rw [hre]
      exact DFunLike.congr_fun (frame_coframe_cornerStill (K := K) h hr ha.1).1 _
    have hpair : DifferentiableWithinAt ℝ (fun a => r.frame a (ξ a)) HeegaardFloer.strip p :=
      hfd.clm_apply hξ
    have hcd : DifferentiableWithinAt ℝ r'.coframe HeegaardFloer.strip p := by
      have hu : IsUnit (r'.frame p) :=
        ⟨⟨r'.frame p, r'.coframe p, hinv'.1, hinv'.2⟩, rfl⟩
      obtain ⟨e, he⟩ := hu
      refine (((he ▸ e.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
        (r'.frame p)).differentiableAt (by simp)).comp_differentiableWithinAt p hfd'
        ).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [cornerZone_mem_nhdsWithin hz] with a ha
        obtain ⟨i₁, i₂⟩ := frame_coframe_cornerStill (K := K) h hr ha.1
        exact (Ring.inverse_unit ⟨r'.frame a, r'.coframe a, i₁, i₂⟩).symm
      · exact (Ring.inverse_unit ⟨r'.frame p, r'.coframe p, hinv'.1, hinv'.2⟩).symm
    have hξ' : DifferentiableWithinAt ℝ (r.reframe r' 0 ξ) HeegaardFloer.strip p := by
      rw [show r.reframe r' 0 ξ = fun a => r'.coframe a (r.frame a (ξ a)) from funext (hre ξ)]
      exact hcd.clm_apply hpair
    have e₁ := frame_triangleOperator_of_flat (r := r') (K := K) (z := y) hp
      (fun v => DFunLike.congr_fun hinv'.1 v) (h.map_eq p hz) hfd'
      (frame_potential_cornerStill h (fun q hq v => hr.frame_coframe hq v) hz) hξ'
    have e₂ := frame_triangleOperator_of_flat (r := r) (K := K) (z := y) hp
      (hr.frame_coframe hp) (h.map_eq p hz) hfd (h.potential_eq p hz) hξ
    rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hp.1), ← e₂] at e₁
    have := congrArg (r'.coframe p) e₁
    rwa [show r'.coframe p (r'.frame p _) = _ from DFunLike.congr_fun hinv'.2 _,
      ← hre] at this
  · have hag := cornerStill_eventually_agree (K := K) h hr hp hz
    obtain ⟨hm, hf, hco, hpo⟩ := cornerStill_of_notMem (r := r) (K := K) hz
    have hev : r.reframe r' 0 ξ =ᶠ[𝓝[HeegaardFloer.strip] p] ξ := by
      filter_upwards [hag, inter_mem_nhdsWithin HeegaardFloer.strip
        (isOpen_compl_singleton.mem_nhds hp.2)] with a ha haT
      rw [hre, ha.2.2.1, hr.coframe_frame haT]
    have hid : ∀ η, r.reframe r' 0 η p = η p := fun η => by
      rw [hre, hco, hr.coframe_frame hp]
    rw [hid]
    simp only [triangleOperator, if_pos hp, hev.fderivWithin_eq (hid ξ), hid ξ]
    rw [show frameStructure r' K p = frameStructure r K p from
      frameStructure_eq_of_agreeAt ⟨hm, hf, hco, hpo⟩, show r'.potential p = r.potential p from hpo]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The new frame agrees with the old one on the edge. -/
theorem frame_cornerStill_edge (h : IsCornerFlat r K y N) (he : p.1 = 0 ∨ p.1 = 1) :
    (cornerStill r K N).frame p = r.frame p := by
  by_cases hz : p ∈ cornerZone N
  · rcases he with h0 | h1
    · exact frame_cornerStill_eq h hz (mixedAbscissa_edge h.one_le hz h0)
    · linarith [(cornerZone_subset h.one_le hz).1]
  · exact (cornerStill_of_notMem hz).2.1

/-- The potential is smooth on the zone. -/
theorem contDiffOn_potential_cornerStill (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip) :
    ContDiffOn ℝ ∞ (cornerStill r K N).potential (cornerZone N) := by
  set M := fun a => r.frame (levelPoint N (mixedAbscissa N a))
  have hM : ContDiffOn ℝ ∞ M (cornerZone N) := contDiffOn_frame_mixed h hr
  have hD : ∀ e : ℝ × ℝ, ContDiffOn ℝ ∞
      (fun a => fderivWithin ℝ M HeegaardFloer.strip a e) (cornerZone N) := fun e a ha => by
    refine (((hM a ha).mono_of_mem_nhdsWithin (cornerZone_mem_nhdsWithin ha)).fderivWithin_right
      Orientation.uniqueDiffOn_strip (m := ∞) le_rfl ha.1.1 |>.clm_apply
        contDiffWithinAt_const).mono fun b hb => hb.1.1
  have hinv : ∀ {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ F (cornerZone N) →
      ∀ {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, (∀ a ∈ cornerZone N,
        (F a).comp (G a) = ContinuousLinearMap.id ℝ _ ∧
          (G a).comp (F a) = ContinuousLinearMap.id ℝ _) →
      ContDiffOn ℝ ∞ G (cornerZone N) := by
    intro F hF G hFG
    have hu : ∀ a ∈ cornerZone N, G a = Ring.inverse (F a) := fun a ha =>
      (Ring.inverse_unit ⟨F a, G a, (hFG a ha).1, (hFG a ha).2⟩).symm
    refine ContDiffOn.congr (fun a ha => ?_) hu
    exact (Units.contDiffAt_ringInverse
      (⟨F a, G a, (hFG a ha).1, (hFG a ha).2⟩ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)
      ).comp_contDiffWithinAt a (hF a ha)
  have hF := contDiffOn_frame_zone h hr
  have hG : ContDiffOn ℝ ∞ r.coframe (cornerZone N) := hinv hF fun a ha => hr.1 a ha.1
  have hL : ContDiffOn ℝ ∞ (fun a => r.coframe (levelPoint N (mixedAbscissa N a)))
      (cornerZone N) :=
    hinv hM fun a ha => hr.1 _ (levelPoint_mem h.one_le (mixedAbscissa_mem h.one_le ha)).1.1
  have hJ : ContDiffOn ℝ ∞ (fun a => (r.frame a).comp ((frameStructure r K a).comp (r.coframe a)))
      (cornerZone N) := hF.clm_comp (h.contDiffOn_lead.clm_comp hG)
  refine (hL.clm_comp ((hD (1, 0)).add (hJ.clm_comp (hD (0, 1))))).congr fun a ha => ?_
  rw [show (cornerStill r K N).potential a = _ from if_pos ha]
  refine congrArg _ (congrArg _ (congrArg (ContinuousLinearMap.comp · _) ?_))
  refine ContinuousLinearMap.ext fun w => ?_
  show _ = r.frame a (r.coframe a ((show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
    K (stripPoint a) (r.map a)) (r.frame a (r.coframe a w))))
  rw [hr.frame_coframe ha.1, hr.frame_coframe ha.1]

end Smooth

/-- Deep in the turned coordinates the frame depends only on the abscissa. -/
theorem frame_cornerStill_deep {q : ℝ × ℝ} (hN : 1 ≤ N) (hs : q ∈ HeegaardFloer.strip)
    (hq : q.2 ≤ -(N + 4)) :
    cornerPoint q ∈ cornerZone N ∧ (cornerStill r K N).frame ∘ cornerPoint
      =ᶠ[𝓝[HeegaardFloer.strip] q] fun a => r.frame (levelPoint N a.1) := by
  obtain ⟨hz, hev⟩ := eventually_mixedAbscissa_eq hN hs hq
  exact ⟨hz, hev.mono fun a ha => by
    rw [Function.comp_apply, frame_cornerStill ha.1, ha.2]⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Standing still**: deep in the turned coordinates of the middle end the map is the vertex,
the frame that of the abscissa and the potential its derivative read in it. -/
theorem cornerStill_static (h : IsCornerFlat r K y N)
    (hr : IsFramedOn r ContactIndependence.triangleStrip) {q : ℝ × ℝ}
    (hs : q ∈ HeegaardFloer.strip) (hq : q.2 ≤ -(N + 4)) :
    (cornerRep (cornerStill r K N) K).map q = y ∧
      (cornerRep (cornerStill r K N) K).frame q = r.frame (levelPoint N q.1) ∧
      (cornerRep (cornerStill r K N) K).potential q = (r.coframe (levelPoint N q.1)).comp
        (derivWithin (fun s => r.frame (levelPoint N s)) (Icc 0 1) q.1) := by
  obtain ⟨hz, hev⟩ := frame_cornerStill_deep (r := r) (K := K) h.one_le hs hq
  have hq0 : q.2 < 0 := by linarith [h.one_le]
  set p := cornerPoint q
  set r' := cornerStill r K N
  set J := (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) y)
  have hf : r'.frame p = r.frame (levelPoint N q.1) := hev.self_of_nhdsWithin hs
  have hs1 : q.1 ∈ Icc (0 : ℝ) 1 := hs.1
  have hL := (levelPoint_mem h.one_le hs1).1
  refine ⟨h.map_eq p hz, hf, ContinuousLinearMap.ext fun w => ?_⟩
  -- the derivatives of the frame in the turned coordinates
  have hFd : DifferentiableWithinAt ℝ r'.frame HeegaardFloer.strip p :=
    ((((contDiffOn_frame_mixed h hr p hz).differentiableWithinAt (by simp))
      ).mono_of_mem_nhdsWithin (cornerZone_mem_nhdsWithin hz)).congr_of_eventuallyEq
        (frame_cornerStill_eventually hz) (frame_cornerStill hz)
  have hℓ : HasDerivWithinAt (fun s => r.frame (levelPoint N s))
      (derivWithin (fun s => r.frame (levelPoint N s)) (Icc 0 1) q.1) (Icc 0 1) q.1 :=
    (((contDiffOn_frame_zone h hr _ hL).comp q.1
      (levelPoint_mem h.one_le hs1).2.2.contDiffWithinAt
      (fun s hs' => (levelPoint_mem h.one_le hs').1)).differentiableWithinAt
        (by simp)).hasDerivWithinAt
  have hcomp := hℓ.hasFDerivWithinAt.comp q (f := Prod.fst) (s := HeegaardFloer.strip)
    hasFDerivWithinAt_fst fun a ha => ha.1
  have hD : ∀ e, fderivWithin ℝ (r'.frame ∘ cornerPoint) HeegaardFloer.strip q e =
      e.1 • derivWithin (fun s => r.frame (levelPoint N s)) (Icc 0 1) q.1 := fun e => by
    rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hs)]
    exact (DFunLike.congr_fun (hcomp.fderivWithin (TR.uniqueDiffOn_strip q hs)) e).trans
      (by simp)
  have h10 := (hD (1, 0)).symm.trans (fderivWithin_comp_cornerPoint hs hq0 hFd (1, 0))
  have h01 := (hD (0, 1)).symm.trans (fderivWithin_comp_cornerPoint hs hq0 hFd (0, 1))
  simp only [one_smul, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add] at h10 h01
  -- the potential
  set c := cornerDerivative q
  set A := frameStructure r' K p
  have hfc : ∀ v, r'.frame p (r'.coframe p v) = v :=
    DFunLike.congr_fun (frame_coframe_cornerStill (K := K) h hr hz.1).1
  have hA : ∀ v, r'.frame p (A v) = J (r'.frame p v) := fun v => by
    refine (hfc _).trans ?_
    exact congrArg (fun x : X => (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) x)
      (r'.frame p v)) (h.map_eq p hz)
  have hJ2 : ∀ v, J (J v) = -v := fun v => by
    have hcf : ∀ v, r.frame p (r.coframe p v) = v := fun v => hr.frame_coframe hz.1 v
    have e : ∀ x, r.frame p (frameStructure r K p x) = J (r.frame p x) := fun x =>
      (hcf _).trans (congrArg (fun b : X => (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
        K (stripPoint p) b) (r.frame p x)) (h.map_eq p hz))
    have := congrArg (r.frame p) (h.sq p hz (r.coframe p v))
    rwa [e, e, map_neg, hcf] at this
  have hP : (r'.frame p) ((cornerRep r' K).potential q w) =
      derivWithin (fun s => r.frame (levelPoint N s)) (Icc 0 1) q.1 w := by
    show r'.frame p (scaleBy (starRingEnd ℂ c) A (r'.potential p w)) = _
    have hpot := frame_potential_cornerStill h (fun q hq v => hr.frame_coframe hq v) hz w
    rw [scaleBy_conj, Punctured.cornerFactor_apply, map_sub, map_smul, map_smul, hA, hpot]
    have e1 := DFunLike.congr_fun h10 w
    have e2 := congrArg J (DFunLike.congr_fun h01 w)
    simp only [add_apply, smul_apply, map_add, map_smul] at e1 e2
    rw [e1, map_add, hJ2]
    linear_combination (norm := module) -e2
  rw [hf] at hP
  refine (hr.coframe_frame hL.1 _).symm.trans ?_
  rw [hP]
  rfl

variable {Tα Tβ Tγ : Set X} {x v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- **It lies over the class** of the representative. -/
theorem isOverTriangle_cornerStill (hr : IsOverTriangle r K ψ) (h : IsCornerFlat r K y N) :
    IsOverTriangle (cornerStill r K N) K ψ := by
  have hfr := isFramedOn_triangle hr
  obtain ⟨hmap, -, hsm, hpot, hedge, hx, hv, -⟩ := hr
  have hfar : ∀ q ∈ HeegaardFloer.strip, ∀ σ : ℤˣ, 1 ≤ ((σ : ℤ) : ℝ) * q.2 →
      q ∉ cornerZone N := fun q _ σ hq hz => by
    have := abs_lt.1 (cornerZone_subset h.one_le hz).2
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hq <;> linarith [this.1, this.2]
  refine ⟨hmap, fun p hp => frame_coframe_cornerStill h hfr hp, ?_, ?_, fun t => ?_,
    Continuation.hasEnd_congr_late hx (T₀ := 1) fun q hq hqT =>
      ⟨rfl, (cornerStill_of_notMem (hfar q hq _ hqT)).2.1,
        (cornerStill_of_notMem (hfar q hq _ hqT)).2.2.2⟩,
    Continuation.hasEnd_congr_late hv (T₀ := 1) fun q hq hqT =>
      ⟨rfl, (cornerStill_of_notMem (hfar q hq _ hqT)).2.1,
        (cornerStill_of_notMem (hfar q hq _ hqT)).2.2.2⟩, ?_⟩
  · rintro ⟨p, w⟩ ⟨hp, -⟩
    by_cases hz : p ∈ cornerZone N
    · have hn : cornerZone N ×ˢ (univ : Set (Fin d → ℂ)) ∈
          𝓝[ContactIndependence.triangleStrip ×ˢ univ] (p, w) := by
        rw [nhdsWithin_prod_eq]
        exact prod_mem_prod (nhdsWithin_mono p (fun a ha => ha.1)
          (cornerZone_mem_nhdsWithin hz)) univ_mem
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hn
      refine ContMDiffWithinAt.congr (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
        (⟨y, r.frame (levelPoint N (mixedAbscissa N a.1)) a.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) ?_
        (fun a ha => by rw [frame_cornerStill ha.1, map_cornerStill, h.map_eq a.1 ha.1])
        (by rw [frame_cornerStill hz, map_cornerStill, h.map_eq p hz])
      have hsrc : (⟨y, r.frame (levelPoint N (mixedAbscissa N p)) w⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) X) ∈
          (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) y).source := by
        rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        exact mem_chart_source _ y
      refine ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))
        y).contMDiffWithinAt_iff (IM := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
        (IB := 𝓘(ℝ, Fin d → ℂ)) (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
          (⟨y, r.frame (levelPoint N (mixedAbscissa N a.1)) a.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (x₀ := (p, w)) hsrc).2
          ⟨contMDiffWithinAt_const, ?_⟩
      refine ContMDiffWithinAt.congr (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
        r.frame (levelPoint N (mixedAbscissa N a.1)) a.2) ?_ (fun a _ => ?_) ?_
      · exact (((contDiffOn_frame_mixed h hfr).comp (f := Prod.fst)
          (s := cornerZone N ×ˢ (univ : Set (Fin d → ℂ))) contDiffOn_fst fun a ha => ha.1).clm_apply
          contDiffOn_snd (p, w) ⟨hz, mem_univ _⟩).contMDiffWithinAt
      all_goals
        rw [Orientation.trivializationAt_snd_eq (mem_extChartAt_source y),
          mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := y)]
        rfl
    · have hev : ∀ᶠ a in 𝓝[ContactIndependence.triangleStrip ×ˢ univ] (p, w),
          AgreeAt (cornerStill r K N) r a.1 a.1 := by
        rw [nhdsWithin_prod_eq]
        exact Eventually.prod_inl ((cornerStill_eventually_agree h hfr hp hz).filter_mono
          (nhdsWithin_mono p sdiff_subset)) _
      refine (hsm _ ⟨hp, mem_univ _⟩).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev] with a ha
        rw [ha.2.1]; rfl
      · rw [(cornerStill_of_notMem hz).2.1]; rfl
  · intro p hp
    by_cases hz : p ∈ cornerZone N
    · exact (contDiffOn_potential_cornerStill h hfr p hz).mono_of_mem_nhdsWithin
        (nhdsWithin_mono p sdiff_subset (cornerZone_mem_nhdsWithin hz))
    · exact (hpot p hp).congr_of_eventuallyEq (((cornerStill_eventually_agree h hfr hp hz
        ).filter_mono (nhdsWithin_mono p sdiff_subset)).mono fun a ha => ha.2.2.2)
        (cornerStill_of_notMem hz).2.2.2
  · obtain ⟨h1, h0, h0'⟩ := hedge t
    have hm1 : ((1 : ℝ), t) ∈ ContactIndependence.triangleStrip :=
      ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, fun e => by simp [Prod.ext_iff] at e⟩
    have hm0 : t ≠ 0 → ((0 : ℝ), t) ∈ ContactIndependence.triangleStrip := fun ht =>
      ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, fun e => ht (congrArg Prod.snd e)⟩
    exact ⟨by rw [frame_cornerStill_edge h (Or.inr rfl)]; exact h1,
      fun ht => by rw [frame_cornerStill_edge h (Or.inl rfl)]; exact h0 ht,
      fun ht => by rw [frame_cornerStill_edge h (Or.inl rfl)]; exact h0' ht⟩
  · set l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s => r.frame (levelPoint N s)
    have hl : ContDiffOn ℝ ∞ l (Icc 0 1) := (contDiffOn_frame_zone h hfr).comp
      (fun s hs => (levelPoint_mem h.one_le hs).2.2.contDiffWithinAt)
      fun s hs => (levelPoint_mem h.one_le hs).1
    have hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) ∧
        Ring.inverse (l s) = r.coframe (levelPoint N s) := fun s hs => by
      obtain ⟨i₁, i₂⟩ := hfr.1 _ (levelPoint_mem h.one_le hs).1.1
      exact ⟨⟨⟨l s, _, i₁, i₂⟩, rfl⟩, Ring.inverse_unit ⟨l s, _, i₁, i₂⟩⟩
    have hst : ∀ q ∈ HeegaardFloer.strip, N + 4 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → _ :=
      fun q hq hqT => cornerStill_static h hfr hq (by simp at hqT; linarith)
    have hld : ContDiffOn ℝ ∞ (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s)
        (Icc 0 1) := by
      refine ContDiffOn.clm_comp (fun s hs => ?_)
        (hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
      obtain ⟨e, he⟩ := (hlu s hs).1
      exact (he ▸ e.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (l s)
        ).comp_contDiffWithinAt s (hl s hs)
    refine Orientation.hasEnd_of_endLimits (R := N + 4) (fun q hq hqT => ?_)
      (fun s hs => (hlu s hs).1)
      ((Orientation.EndLimit.const _ _).congr (T₀ := N + 4) fun q hq hqT => ?_)
      ((Orientation.EndLimit.of_fst hl _).congr (T₀ := N + 4) fun q hq hqT => ?_)
      ((Orientation.EndLimit.of_fst hld _).congr (T₀ := N + 4) fun q hq hqT => ?_)
    · rw [(hst q hq hqT).1]
      exact mem_extChartAt_source y
    · rw [(hst q hq hqT).1]
    · show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) y)
        ((cornerRep (cornerStill r K N) K).map q) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp _ = _
      rw [(hst q hq hqT).1, (hst q hq hqT).2.1,
        mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := y)]
      exact ContinuousLinearMap.id_comp _
    · rw [(hst q hq hqT).2.2, (hlu q.1 hq.1).2]
      rfl

end FarFloer.Signs

end
