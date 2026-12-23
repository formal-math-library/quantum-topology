/-
The relative Chern number of a curve is the degree of the contact planes.
-/
import Canon.Lemmas.EmbeddedContact.Index.LocalFrame
import Canon.Lemmas.FloerApplications.Taubes.Frames.ContactPlanes

/-!
# The degree of the contact planes along a curve

## Main results

* `FarFloer.Taubes.hasLineDegree_contactPart`: the relative Chern number of a curve is the degree of
  the field of contact planes.
-/

universe u

open BorderedFloer.Strips.Adjunction EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {c : ℤ}

/-- Quotients of vectors in a contact plane. -/
theorem complexQuotient_contact (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M)
    {w : Space} (hw : contactCovector α x w = 0) (y : Space) :
    complexQuotient α J x (0, w) (0, y) =
      planeCoord (E := Space) (Manifold.extDeriv (𝓡 3) α x) (J x) w y := by
  have h := isComplexPlane hα hJ x
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  have hR : L (reebVector α x) = 0 :=
    (isStableStructure_of_isContactForm hα hJ).complex_field x
  have hL (w : Space) : contactCovector α x (L w) = 0 := h.apply_structure w
  have h1 (y : Space) : metricForm α J x (0, w) (0, y) = η ![w, L y] := by
    rw [metricForm_apply]
    change (0 : ℝ) * 0 + (contactCovector α x w * contactCovector α x y + η ![w, L y]) = _
    rw [hw, zero_mul, zero_mul, zero_add, zero_add]
  have h2 : metricForm α J x (complexStructure α J x (0, w)) (0, y) = η ![w, y] := by
    rw [metricForm_apply]
    change -contactCovector α x w * 0 + (contactCovector α x ((0 : ℝ) • reebVector α x + L w) *
      contactCovector α x y + η ![(0 : ℝ) • reebVector α x + L w, L y]) = _
    rw [zero_smul, zero_add, hL, mul_zero, zero_mul, zero_add, zero_add]
    exact h.form_structure_structure hR w y
  rw [complexQuotient, h1, h1, h2]
  refine Eq.trans ?_ (planeCoord_apply (E := Space) η L w y).symm
  rw [show η ![w, L y] = η ![y, L w] from h.form_structure_comm hR w y]

/-- **The relative Chern number is the degree of the contact planes.** -/
theorem hasLineDegree_contactPart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hc : HasRelativeChernNumber α ψ v c) : HasLineDegree α J ψ v (contactPart α v) c := by
  obtain ⟨⟨hm, hC, hT, hsm, hends⟩, s, K, hK, hKi, hs, hker, hψ, Z, hZ, hsign, rfl⟩ := hc
  have hI : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  have h1 {z : v.Domain} (hz : z ∈ v.interior) : contactPart α v z (0, s z) = (0, s z) :=
    contactPart_of_eq_zero ((contactCovector_apply _ _).trans (hker z hz))
  refine ⟨fun z => (0, s z), Z, zeroSign α (fun z => (v.map z).2) s, fun z hz => ?_,
    ⟨contMDiffOn_const, hs⟩, fun z hz => h1 hz, fun z hz h => ?_, fun z hz => ?_, fun p hp => ?_,
    rfl⟩
  · exact (hZ ▸ hz : z ∈ {z ∈ v.interior | s z = 0}).1
  · exact hz.2 (hZ ▸ ⟨hz.1, congrArg Prod.snd h⟩)
  · have hz' : z ∈ {z ∈ v.interior | s z = 0} := hZ ▸ Finset.mem_coe.2 hz
    obtain ⟨φ, hφk, hφ0, hφ⟩ := exists_localFrame hα hJ (v.map z).2
    have hsrc := (chartAt (EuclideanSpace ℝ (Fin 3)) (v.map z).2).open_source
    have hf (w : v.Domain) (hw : w ∈ v.interior) :
        ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (v.map z).2) w :=
      (contMDiff_snd.comp_contMDiffOn hsm).contMDiffAt (hI.mem_nhds hw)
    have hφf (w : v.Domain) (hw : w ∈ v.interior)
        (hw' : (v.map w).2 ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) (v.map z).2).source) :
        ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
          (fun z => (⟨(v.map z).2, φ (v.map z).2⟩ : TangentBundle (𝓡 3) M)) w :=
      (hφ.contMDiffAt (hsrc.mem_nhds hw')).comp w (hf w hw)
    obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hI.mem_nhds hz'.1)
      ((hf z hz'.1).continuousAt (hsrc.mem_nhds (mem_chart_source _ _))))
      (eventually_ne_zero (hφf z hz'.1 (mem_chart_source _ _)).continuousAt hφ0))
    refine ⟨fun z => (0, φ (v.map z).2), U, hUo, hzU, ⟨contMDiffOn_const, fun w hw =>
      (hφf w (hU hw).1.1 (hU hw).1.2).contMDiffWithinAt⟩, fun w hw => ⟨fun h => (hU hw).2
        (congrArg Prod.snd h), ?_⟩, ?_⟩
    · exact contactPart_of_eq_zero ((contactCovector_apply _ _).trans (hφk _))
    · refine (hasOrder_zeroSign hα hJ (w := fun z => φ (v.map z).2) ?_ hφ0 ?_ hz'.2
        (hsign z hz)).congr (.of_forall fun ζ => complexQuotient_contact hα hJ _
          ((contactCovector_apply _ _).trans (hφk _)) _)
      · filter_upwards [hUo.mem_nhds hzU] with w hw
        exact ⟨(hφf w (hU hw).1.1 (hU hw).1.2).continuousAt, hφk _⟩
      · filter_upwards [hI.mem_nhds hz'.1] with w hw using hs.contMDiffAt (hI.mem_nhds hw)
  · filter_upwards [nhdsNE_le_cofinite p v.punctures.finite_toSet.compl_mem_cofinite,
      nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKi h hp)] with z hz hzK
    rw [← hψ z ⟨hz, hzK⟩, h1 hz]

end FarFloer.Taubes
