/-
Vertices and class of the rectangles near a given one.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBand
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuli

/-!
# Rectangles near a rectangle

Where tori that follow each other meet in finitely many points, the rectangles near a given one,
of nearby heights, have its vertices; read through the translation in a band they are close
rectangles of its height, so they have its class.

## Main results

* `FloerAnalysis.eventually_rectangle_vertices_eq`: the vertices are locally constant.
* `FloerAnalysis.eventually_rectangleClassAt_near`: so is the class.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis.CloseMaps
open scoped Topology Real

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X} {h : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}


/-- A vertex of a rectangle lies on the two tori that meet there. -/
theorem rectangle_vertices_mem (hh : 0 < h)
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u) :
    (x ∈ Ta ∩ Tb ∧ y ∈ Tb ∩ Tc) ∧ z ∈ Tc ∩ Td ∧ v ∈ Ta ∩ Td := by
  obtain ⟨hl, hlm, hm⟩ := tanh_heights hh
  have hn : ∀ c : ℝ, ‖(heightPoint c : ℂ)‖ = 1 ∧ (heightPoint c : ℂ).re ≤ 0 ∧
      (heightPoint c : ℂ).im = Real.tanh (π * c) := fun c => by
    have hn1 : ‖stripMap ((c : ℂ) * Complex.I)‖ = 1 := norm_stripMap_of_re_eq_zero (by simp)
    refine ⟨hn1, (re_stripMap_neg_of_re_eq_zero (by simp)).le, ?_⟩
    show (stripMap ((c : ℂ) * Complex.I)).im = _
    rw [← discHeight_of_norm_eq_one hn1, discHeight_stripMap (by simp)]
    simp
  obtain ⟨h1, -, -, -, a1, b1, -, -⟩ := hu ⟨-Complex.I, by simp⟩ (by simp)
  obtain ⟨-, -, -, h4, a4, -, -, d4⟩ := hu ⟨Complex.I, by simp⟩ (by simp)
  obtain ⟨-, h2, -, -, -, b2, c2, -⟩ := hu (heightPoint 0) (hn 0).1
  obtain ⟨-, -, h3, -, -, -, c3, d3⟩ := hu (heightPoint h) (hn h).1
  have e0 : (heightPoint 0 : ℂ).im = 0 := by simpa using (hn 0).2.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← h1 rfl]
    exact ⟨a1 (by simp), b1 (by simp) (by simp)⟩
  · rw [← h2 (hn 0).2.1 e0]
    exact ⟨b2 (hn 0).2.1 e0.le, c2 (hn 0).2.1 e0.ge (e0.trans_le hlm.le)⟩
  · rw [← h3 (hn h).2.1 (hn h).2.2]
    exact ⟨c3 (hn h).2.1 (hlm.le.trans (hn h).2.2.ge) (hn h).2.2.le,
      d3 (hn h).2.1 (hn h).2.2.ge⟩
  · rw [← h4 rfl]
    exact ⟨a4 (by simp), d4 (by simp) (by simpa using hm.le)⟩

/-- **The vertices are locally constant.** -/
theorem eventually_rectangle_vertices_eq [T1Space X] (hfab : (Ta ∩ Tb).Finite)
    (hfbc : (Tb ∩ Tc).Finite) (hfcd : (Tc ∩ Td).Finite) (hfad : (Ta ∩ Td).Finite)
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u) :
    ∀ᶠ q : ℝ × C(closedBall (0 : ℂ) 1, X) in 𝓝 (h, u), ∀ x' y' z' v', 0 < q.1 →
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) Ta Tb Tc Td x' y' z' v') q.2 →
      x' = x ∧ y' = y ∧ z' = z ∧ v' = v := by
  have key : ∀ (F : Set X), F.Finite → ∀ (k : Fin 4),
      ∀ᶠ q : ℝ × C(closedBall (0 : ℂ) 1, X) in 𝓝 (h, u),
        q.2 (rectangleVertex q.1 k) ∈ F → q.2 (rectangleVertex q.1 k) = u (rectangleVertex h k) := by
    intro F hF k
    have hcv : Continuous fun c : ℝ => rectangleVertex c k := by
      fin_cases k
      · exact continuous_const
      · exact continuous_const
      · exact continuous_heightPoint
      · exact continuous_const
    have hc : Continuous fun q : ℝ × C(closedBall (0 : ℂ) 1, X) => q.2 (rectangleVertex q.1 k) :=
      continuous_eval.comp (continuous_snd.prodMk (hcv.comp continuous_fst))
    refine ((hc.continuousAt (x := (h, u))).eventually_mem ((hF.sdiff
      (t := {u (rectangleVertex h k)})).isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl)).mono
        fun q hq hm => by_contra fun hne => hq ⟨hm, hne⟩
  filter_upwards [key _ hfab 0, key _ hfbc 1, key _ hfcd 2, key _ hfad 3] with q k0 k1 k2 k3
    x' y' z' v' hq hq'
  obtain ⟨⟨mx, my⟩, mz, mv⟩ := rectangle_vertices_mem hq hq'
  have e := apply_rectangleVertex hq'
  have e₀ := apply_rectangleVertex hu
  rw [e 0, e₀ 0] at k0
  rw [e 1, e₀ 1] at k1
  rw [e 2, e₀ 2] at k2
  rw [e 3, e₀ 3] at k3
  exact ⟨k0 mx, k1 my, k2 mz, k3 mv⟩

/-- **The class is locally constant.** -/
theorem eventually_rectangleClassAt_near {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hh : 0 < h)
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u) :
    ∀ᶠ q : ℝ × C(closedBall (0 : ℂ) 1, X) in 𝓝 (h, u), ∀ (hq : 0 < q.1)
      (hw : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * q.1)) Ta Tb Tc Td x y z v) q.2),
      rectangleClassAt (tanh_heights hq) q.2 hw = rectangleClassAt (tanh_heights hh) u hu := by
  obtain ⟨p, hpc, hp0, -, hpm, -, -⟩ := exists_rectangleBand hh
  set G : ℝ × C(closedBall (0 : ℂ) 1, X) → C(closedBall (0 : ℂ) 1, X) :=
    fun q => q.2.comp (p (q.1 - h)) with hG
  have hGc : Continuous G :=
    continuous_snd.compCM (hpc.comp (continuous_fst.sub continuous_const))
  have hclose : ∀ᶠ q in 𝓝 (h, u), ∀ ζ, (u ζ, G q ζ) ∈ N := by
    refine (isCompact_univ.eventually_forall_of_forall_eventually fun ζ _ => ?_).mono
      fun q hq ζ => hq ζ (mem_univ _)
    have hc : Continuous fun a : (ℝ × C(closedBall (0 : ℂ) 1, X)) × closedBall (0 : ℂ) 1 =>
        (u a.2, G a.1 a.2) :=
      (u.continuous.comp continuous_snd).prodMk
        (continuous_eval.comp ((hGc.comp continuous_fst).prodMk continuous_snd))
    exact hc.continuousAt.eventually_mem (hopen.mem_nhds (by simp [hG, hp0, hdiag]))
  have hsmall : ∀ᶠ q : ℝ × C(closedBall (0 : ℂ) 1, X) in 𝓝 (h, u), |q.1 - h| ≤ h / 4 :=
    ((continuous_fst.sub continuous_const).abs.continuousAt.eventually
      (Iio_mem_nhds (by simpa using (by linarith : (0 : ℝ) < h / 4)))).mono fun _ hq => le_of_lt hq
  filter_upwards [hclose, hsmall] with q hq hs hqp hw
  have hm : IsRectangleMap 0 (Real.tanh (π * h)) 0 (Real.tanh (π * q.1)) (p (q.1 - h)) := by
    simpa using hpm _ hs
  rw [← rectangleClassAt_comp (tanh_heights hh) (tanh_heights hqp) hm hw]
  exact (rectangleClassAt_eq_of_close hN (tanh_heights hh) hu (hm.boundaryIn_comp hw) hq).symm

end FloerAnalysis
