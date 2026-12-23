/-
The fields of a representative glued at the middle corner as the patching needs them.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerAgree
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatched

/-!
# The fields at the middle corner for the patching

For a long neck the lead fields of the glued scaled pair, of the scaled triangle and of the scaled
strip are bounded uniformly in the neck and the scaling, the first two are square roots of minus
one that are continuous inside the strip, and they agree where the patching sees both: this asks
nothing of the class of the glued triangle.

## Main results

* `FarFloer.Signs.exists_cornerFields`: the fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Punctured (cornerFactor)
open FloerAnalysis.Orientation (IsTamedPath lead isSupContinuous_lead isContinuousFamily_const
  continuousOn_coefficients_scaled IsFredholmField two_lt_four four_ne_top)
open FarFloer.ContactIndependence (triangleStrip cornerCoordinate cornerDerivative cornerRep
  IsOverTriangle IsTriangleStatic)
open FarFloer.ContactIndependence.TriangleOrientation (glueCorner stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y' y v : X} {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {φ : WhitneyClass Tβ Tγ y' y}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ}
  {F : FramedTriple (d := d) Tα Tβ Tγ}

/-- **The fields of the glued scaled pair** for long necks: bounded square roots of minus one that
are those of the triangle later than `-3 T / 2` at the middle corner and those of the strip, read
there, earlier than `-T / 2`. -/
theorem exists_cornerFields [T2Space X] (hJ : IsTamedPath Tβ Tγ Jbc) (hF : F.ExtendsLocally)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r'.frame (s, R) = (cornerRep r K).frame (s, -R)) :
    ∃ a T₀ : ℝ, 0 ≤ a ∧ 10 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      let A := ContactIndependence.frameStructure
        (scaledTriangleRep (glueCorner r r' Jbc T) K τ) (scaledFamily τ K)
      let A₁ := ContactIndependence.frameStructure (scaledTriangleRep r K τ) (scaledFamily τ K)
      let A₂ := lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)
      IsBoundedLead A a ∧ (∀ p ∈ interior strip, ∀ w, A p (A p w) = -w) ∧
      IsBoundedLead A₁ a ∧ (∀ p ∈ interior strip, ∀ w, A₁ p (A₁ p w) = -w) ∧
      (∀ u ∈ interior strip, ‖A₂ u‖ ≤ a) ∧
      (∀ p ∈ interior strip, -3 * T / 2 ≤ (cornerCoordinate p).2 → A p = A₁ p ∧
        (scaledTriangleRep (glueCorner r r' Jbc T) K τ).potential p =
          (scaledTriangleRep r K τ).potential p) ∧
      ∀ p ∈ interior strip, (cornerCoordinate p).2 ≤ -T / 2 →
        A p = A₂ (stripPointAtCorner T p) ∧
          (scaledTriangleRep (glueCorner r r' Jbc T) K τ).potential p =
            (cornerFactor (A p) (cornerDerivative (cornerCoordinate p))⁻¹).comp
              (r'.potential (stripPointAtCorner T p)) := by
  obtain ⟨a₁, -, hb₁⟩ := hK.exists_bound_scaled hr
  have hadm : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholmField 4 two_lt_four four_ne_top
      (lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc)) r'.potential :=
    fun τ hτ => (hJ.scaled hτ).isFredholmField hF.2.1 hr'
  obtain ⟨a₂, -, hb₂⟩ := FloerAnalysis.Orientation.IsSupContinuous.exists_bound
    (A := fun τ => lead r' (FloerAnalysis.Scaling.scaledPath (fun _ _ => τ) Jbc))
    (isSupContinuous_lead (r := fun _ => r') (g := fun _ : ℝ => (0 : ℝ)) continuousOn_const
      (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => hr') (isContinuousFamily_const hr')
      (fun w => continuousOn_coefficients_scaled (J := fun _ : ℝ => Jbc) (c := fun t => t)
        continuousOn_const (fun _ _ => hJ) continuousOn_id (mapsTo_id _) w) isCompact_Icc)
    isCompact_Icc fun τ hτ => (hadm τ hτ).exists_bound.imp fun C hC q hq => (hC q hq).1
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hK.eventually_scaled_glueCorner_eq hJ hr hr' hst hst' hseam)
  refine ⟨max (max a₁ a₂) 0, max 10 T₀, le_max_right _ _, le_max_left _ _, fun T hT τ hτ => ?_⟩
  intro A A₁ A₂
  have hT10 : 10 ≤ T := (le_max_left _ _).trans hT
  have hag := hT₀ T ((le_max_right _ _).trans hT) τ
  have hlate : ∀ p ∈ interior strip, -3 * T / 2 ≤ (cornerCoordinate p).2 → A p = A₁ p ∧
      (scaledTriangleRep (glueCorner r r' Jbc T) K τ).potential p =
        (scaledTriangleRep r K τ).potential p := fun p hp h =>
    (hag p (interior_strip_subset_triangleStrip hp)).1 (by linarith)
  have hearly : ∀ p ∈ interior strip, (cornerCoordinate p).2 ≤ -T / 2 →
      A p = A₂ (stripPointAtCorner T p) ∧
        (scaledTriangleRep (glueCorner r r' Jbc T) K τ).potential p =
          (cornerFactor (A p) (cornerDerivative (cornerCoordinate p))⁻¹).comp
            (r'.potential (stripPointAtCorner T p)) := fun p hp h => by
    obtain ⟨e, e'⟩ := (hag p (interior_strip_subset_triangleStrip hp)).2 h
    refine ⟨e, ?_⟩
    rw [show A p = A₂ (stripPointAtCorner T p) from e, ← scaleBy_conj, map_inv₀, e']
    rfl
  have hq : ∀ p ∈ interior strip, stripPointAtCorner T p ∈ interior strip := fun p hp => by
    have hu := FloerAnalysis.mem_interior_strip_iff.1 (cornerCoordinate_interior hp).1
    refine FloerAnalysis.mem_interior_strip_iff.2 ?_
    simpa [stripPointAtCorner, FloerAnalysis.complexStrip,
      Complex.equivRealProdCLM_symm_apply] using hu
  have hsq₁ : ∀ p ∈ interior strip, ∀ w, A₁ p (A₁ p w) = -w := fun p hp => DFunLike.congr_fun
    ((hK.scaled hτ).frameStructure_mul_self hr (interior_strip_subset_triangleStrip hp))
  have hsq₂ : ∀ u ∈ interior strip, ∀ w, A₂ u (A₂ u w) = -w := fun u hu =>
    FloerAnalysis.Orientation.lead_lead hr' (hJ.scaled hτ).1 (interior_subset hu)
  have hcc : ContinuousOn cornerCoordinate (interior strip) := fun p hp => by
    rw [← holoMap_cornerRead]
    exact (FloerAnalysis.hasFDerivAt_holoMap (cornerRead_spec.2.2 _
      (FloerAnalysis.mem_interior_strip_iff.1 hp))).continuousAt.continuousWithinAt
  have hA₁c : ContinuousOn A₁ (interior strip) :=
    ((hK.scaled hτ).contDiffOn_frameStructure hr).continuousOn.mono
      interior_strip_subset_triangleStrip
  have hb₁' : ∀ p ∈ interior strip, ‖A₁ p‖ ≤ max (max a₁ a₂) 0 := fun p hp =>
    (hb₁ τ hτ p (interior_strip_subset_triangleStrip hp)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hb₂' : ∀ u ∈ interior strip, ‖A₂ u‖ ≤ max (max a₁ a₂) 0 := fun u hu =>
    (hb₂ τ hτ u (interior_subset hu)).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_, ⟨hA₁c, hb₁'⟩, hsq₁, hb₂', hlate,
    hearly⟩
  · rcases lt_or_ge (-3 * T / 2) (cornerCoordinate p).2 with h | h
    · refine (hA₁c p hp).congr_of_eventuallyEq ?_ (hlate p hp h.le).1
      filter_upwards [self_mem_nhdsWithin, (continuous_snd.comp_continuousOn hcc p hp)
        (Ioi_mem_nhds h)] with p' hp' h'
      exact (hlate p' hp' (le_of_lt h')).1
    · have hsp : ContinuousWithinAt (stripPointAtCorner T) (interior strip) p :=
        ((continuous_fst.prodMk (continuous_snd.add continuous_const)).comp_continuousOn hcc) p hp
      have hm : MapsTo (stripPointAtCorner T) (interior strip) HeegaardFloer.strip :=
        fun p' hp' => interior_subset (hq p' hp')
      refine (((hadm τ hτ).continuousOn_lead _ (hm hp)).comp hsp hm).congr_of_eventuallyEq ?_
        (hearly p hp (by linarith)).1
      filter_upwards [self_mem_nhdsWithin, (continuous_snd.comp_continuousOn hcc p hp)
        (Iio_mem_nhds (show (cornerCoordinate p).2 < -T / 2 by linarith))] with p' hp' h'
      exact (hearly p' hp' (le_of_lt h')).1
  · rcases le_or_gt (-3 * T / 2) (cornerCoordinate p).2 with h | h
    · rw [(hlate p hp h).1]
      exact hb₁' p hp
    · rw [(hearly p hp (by linarith)).1]
      exact hb₂' _ (hq p hp)
  · rcases le_or_gt (-3 * T / 2) (cornerCoordinate p).2 with h | h
    · rw [(hlate p hp h).1]
      exact hsq₁ p hp
    · rw [(hearly p hp (by linarith)).1]
      exact hsq₂ _ (hq p hp)

end FarFloer.Signs
