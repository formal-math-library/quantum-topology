/-
Representatives with one map that differ only where the map stands still.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.CornerStill
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.SegmentSign

/-!
# Changes of frame where the map stands still

At a point where the map of a representative is one point and its potential is the derivative of
the frame in the equation the operator is the equation applied to vectors at that point, whatever
the frame.  Two representatives with one map that agree near every other point of the triangle
therefore have operators that correspond under the change of frame, and one sign.

## Main definitions

* `FarFloer.Signs.IsFlatAt`: the condition at a point.

## Main results

* `FarFloer.Signs.triangleOperator_reframe_of_flat`: the operators correspond.
* `FarFloer.Signs.sign_evalBorder_of_flat`: an evaluation where the frames agree keeps its sign.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (frameStructure triangleOperator triangleSections triangleTargets
  triangleForms IsOverTriangle TriangleDeterminantOrientation)
open FloerAnalysis.Continuation (evalBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {z : X} {p : ℝ × ℝ}

/-- At `p` the map is `z`, the frame is differentiable and the potential is its derivative in the
equation at `z`. -/
def IsFlatAt (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (z : X)
    (p : ℝ × ℝ) : Prop :=
  r.map p = z ∧ DifferentiableWithinAt ℝ r.frame HeegaardFloer.strip p ∧
    ∀ w, r.frame p (r.potential p w) = fderivWithin ℝ r.frame HeegaardFloer.strip p (1, 0) w +
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) z)
        (fderivWithin ℝ r.frame HeegaardFloer.strip p (0, 1) w)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The operators correspond** where the representatives agree nearby or both are flat at one
point of the manifold. -/
theorem triangleOperator_reframe_of_flat (hr : IsFramedOn r ContactIndependence.triangleStrip)
    (hr' : IsFramedOn r' ContactIndependence.triangleStrip)
    (hp : p ∈ ContactIndependence.triangleStrip)
    (h : (∀ᶠ a in 𝓝[HeegaardFloer.strip] p, AgreeAt r' r a a) ∨
      ∃ z, IsFlatAt r K z p ∧ IsFlatAt r' K z p)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : DifferentiableWithinAt ℝ ξ HeegaardFloer.strip p) :
    triangleOperator r' K (r.reframe r' 0 ξ) p = r.reframe r' 0 (triangleOperator r K ξ) p := by
  have hre : ∀ (η : ℝ × ℝ → Fin d → ℂ) (a : ℝ × ℝ),
      r.reframe r' 0 η a = r'.coframe a (r.frame a (η a)) := fun η a => by
    simp [StripRep.reframe]
  have hT : ContactIndependence.triangleStrip ∈ 𝓝[HeegaardFloer.strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)
  rcases h with hag | ⟨z, ⟨hm, hfd, hpot⟩, hm', hfd', hpot'⟩
  · obtain ⟨am, af, ac, ap⟩ := hag.self_of_nhdsWithin hp.1
    have hev : r.reframe r' 0 ξ =ᶠ[𝓝[HeegaardFloer.strip] p] ξ := by
      filter_upwards [hag, hT] with a ha haT
      rw [hre, ha.2.2.1, hr.coframe_frame haT]
    have hid : ∀ η, r.reframe r' 0 η p = η p := fun η => by
      rw [hre, ac, hr.coframe_frame hp]
    rw [hid]
    simp only [triangleOperator, if_pos hp, hev.fderivWithin_eq (hid ξ), hid ξ]
    rw [show frameStructure r' K p = frameStructure r K p from
      frameStructure_eq_of_agreeAt ⟨am, af, ac, ap⟩, ap]
  · have hcd : DifferentiableWithinAt ℝ r'.coframe HeegaardFloer.strip p := by
      obtain ⟨i₁, i₂⟩ := hr'.1 p hp
      obtain ⟨e, he⟩ : IsUnit (r'.frame p) := ⟨⟨r'.frame p, r'.coframe p, i₁, i₂⟩, rfl⟩
      refine (((he ▸ e.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse
        (r'.frame p)).differentiableAt (by simp)).comp_differentiableWithinAt p hfd'
        ).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hT] with a ha
        exact (Ring.inverse_unit ⟨r'.frame a, r'.coframe a, (hr'.1 a ha).1, (hr'.1 a ha).2⟩).symm
      · exact (Ring.inverse_unit ⟨r'.frame p, r'.coframe p, i₁, i₂⟩).symm
    have hev : (fun a => r'.frame a (r.reframe r' 0 ξ a)) =ᶠ[𝓝[HeegaardFloer.strip] p]
        fun a => r.frame a (ξ a) := by
      filter_upwards [hT] with a ha
      rw [hre]
      exact hr'.frame_coframe ha _
    have hξ' : DifferentiableWithinAt ℝ (r.reframe r' 0 ξ) HeegaardFloer.strip p := by
      rw [show r.reframe r' 0 ξ = fun a => r'.coframe a (r.frame a (ξ a)) from funext (hre ξ)]
      exact hcd.clm_apply (hfd.clm_apply hξ)
    have e₁ := frame_triangleOperator_of_flat (r := r') (K := K) (z := z) hp
      (hr'.frame_coframe hp) hm' hfd' hpot' hξ'
    have e₂ := frame_triangleOperator_of_flat (r := r) (K := K) (z := z) hp
      (hr.frame_coframe hp) hm hfd hpot hξ
    rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hp.1), ← e₂] at e₁
    have := congrArg (r'.coframe p) e₁
    rwa [hr'.coframe_frame hp, ← hre] at this

variable {Tα Tβ Tγ : Set X} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}

/-- **The sign of an evaluation where the frames agree** is that in the other representative. -/
theorem sign_evalBorder_of_flat (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
    {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ q ∈ ContactIndependence.triangleStrip, r'.map q = r.map q)
    (h : ∀ q ∈ ContactIndependence.triangleStrip,
      (∀ᶠ a in 𝓝[HeegaardFloer.strip] q, AgreeAt r' r a a) ∨
        ∃ z, IsFlatAt r K z q ∧ IsFlatAt r' K z q)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ ContactIndependence.triangleStrip)
    (hf₀ : r'.frame p₀ = r.frame p₀) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (evalBorder p₀ ℓ).IsFraming (triangleOperator r K) (triangleSections d)
      (triangleTargets d) (triangleForms d)) :
    (evalBorder p₀ ℓ).IsFraming (triangleOperator r' K) (triangleSections d)
        (triangleTargets d) (triangleForms d) ∧
      o.sign ψ K r' (evalBorder p₀ ℓ) = o.sign ψ K r (evalBorder p₀ ℓ) := by
  have hfr := isFramedOn_triangle hr
  have hint : ∀ ξ ∈ triangleSections d, ∀ q ∈ ContactIndependence.triangleStrip,
      triangleOperator r' K (r.reframe r' 0 ξ) q = r.reframe r' 0 (triangleOperator r K ξ) q :=
    fun ξ hξ q hq => triangleOperator_reframe_of_flat hfr (isFramedOn_triangle hr') hq (h q hq)
      (differentiableWithinAt_strip hξ.1.2.1 hq)
  have e : (evalBorder p₀ ℓ).transport (r.reframe r' 0) (r'.reframe r 0) = evalBorder p₀ ℓ := by
    rw [evalBorder_transport, show (r.coframe p₀).comp (r'.frame p₀) = _ from
      hf₀.symm ▸ (hr.2.1 p₀ hp₀).2, ContinuousLinearMap.comp_id]
  have hb' := isFraming_reframe_of_intertwines hr hr' hm hint hb
  have h' := o.sign_reframe ψ K r r' _ hK hr hr' hm (fun ξ hξ q hq => hint ξ hξ q
    ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩,
      fun e' => hq.1.1.ne' (by rw [mem_singleton_iff.1 e']; rfl)⟩) hb hb'
  rw [e] at hb' h'
  exact ⟨hb', h'⟩

end FarFloer.Signs

end
