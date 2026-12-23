/-
The form of the surface and the transport of boundary colours.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Transport
import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Coordinates
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Inverse

/-!
# The transport to `H_ℚ`

## Main results

* `CylinderLie.existsUnique_isIntersectionForm`: the intersection form.
* `CylinderLie.component_transport_congr`: a term depends only on one part of the series.
* `CylinderLie.component_transport_comp`: composition goes to the product.
* `CylinderLie.bijOn_transport_connected`: the bijection on connected diagrams.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open SymplecticJacobi

variable {g : ℕ}

/-- Connected diagrams without struts of one internal degree. -/
abbrev connectedStrutless (g k : ℕ) : Submodule ℚ (JacobiSeries ℚ (Fin g ⊕ Fin g)) :=
  LinearMap.range (JacobiSeries.connectedPart ℚ _ ∘ₗ JacobiSeries.yPart ℚ _ ∘ₗ
    JacobiSeries.iDegreePart ℚ _ k)

/-- **There is exactly one intersection form** on `H_ℚ`. -/
theorem existsUnique_isIntersectionForm (g : ℕ) :
    ∃! ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ, IsIntersectionForm ω := by
  refine ⟨standardForm g, isIntersectionForm_standardForm g, fun ω hω => ?_⟩
  have h := isIntersectionForm_standardForm g
  have skew : ∀ {B : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ},
      IsIntersectionForm B → ∀ x y, B y x = -B x y := fun {B} hB x y => by
    have := hB.1 (x + y)
    simp only [map_add, LinearMap.add_apply, hB.1, zero_add, add_zero] at this
    linarith
  refine hom_ext_rationalClasses (fun i => hom_ext_rationalClasses (fun j => ?_) fun j => ?_)
    fun i => hom_ext_rationalClasses (fun j => ?_) fun j => ?_
  · rw [(hω.2 i j).1, (h.2 i j).1]
  · rw [(hω.2 i j).2.2, (h.2 i j).2.2]
  · rw [skew hω, skew h, (hω.2 j i).2.2, (h.2 j i).2.2]
  · rw [(hω.2 i j).2.1, (h.2 i j).2.1]

variable (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)

/-- A value of `Z̃^Y` carried to `H_ℚ` is the image of a value of the LMO invariant, as the
diagrams with struts go to zero. -/
theorem exists_isYValue_iff (Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)) (x : Cylinder g)
    (s : Series (RationalHomology g)) :
    (∃ u, IsYValue Φ x u ∧ s = Series.chiInverseSPhi ω rationalMeridian rationalParallel u) ↔
      ∃ z, IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z ∧
        s = Series.chiInverseSPhi ω rationalMeridian rationalParallel z.1 := by
  constructor
  · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, Series.chiInverseSPhi_yPart ω rationalMeridian rationalParallel z.1⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩,
      (Series.chiInverseSPhi_yPart ω rationalMeridian rationalParallel z.1).symm⟩

/-- A term of the transport depends only on the part without struts of that internal degree. -/
theorem component_transport_congr (k : ℕ) (z z' : TsA ℚ g g)
    (h : JacobiSeries.yPart ℚ _ (JacobiSeries.iDegreePart ℚ _ k z.1) =
      JacobiSeries.yPart ℚ _ (JacobiSeries.iDegreePart ℚ _ k z'.1)) :
    (Series.chiInverseSPhi ω rationalMeridian rationalParallel z.1).component k =
      (Series.chiInverseSPhi ω rationalMeridian rationalParallel z'.1).component k := by
  change ∑ d ∈ Finset.range (2 * k + 1), Space.chiInverseSPhi ω rationalMeridian rationalParallel
      (GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ k z.1)) =
    ∑ d ∈ Finset.range (2 * k + 1), Space.chiInverseSPhi ω rationalMeridian rationalParallel
      (GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ k z'.1))
  refine Finset.sum_congr rfl fun d _ => ?_
  have h' := congrArg (GradedCompletion.component _ d) h
  simp only [JacobiSeries.yPart, GradedCompletion.component_mapL] at h'
  rw [← Space.chiInverseSPhi_keepY, h', Space.chiInverseSPhi_keepY]

variable {ω}

/-- **The transport carries composition to the product.** -/
theorem component_transport_comp (hω : IsIntersectionForm ω) (n : ℕ) (u v : TsA ℚ g g)
    (hu : u.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ u.1)
    (hv : v.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ v.1) :
    (Series.chiInverseSPhi ω rationalMeridian rationalParallel (TsA.comp u v).1).component n =
      ∑ i ∈ Finset.range (n + 1),
      Space.star ω ((Series.chiInverseSPhi ω rationalMeridian rationalParallel u.1).component i)
        ((Series.chiInverseSPhi ω rationalMeridian rationalParallel v.1).component (n - i)) :=
  Series.component_chiInverseSPhi_comp ω _ _ hω.1 (fun i j => (hω.2 i j).1)
    (fun i j => (hω.2 i j).2.1) (fun i j => (hω.2 i j).2.2) n u v hu hv

variable (ω)

/-- The coordinates along the parallels and the meridians. -/
def colourCoord (g : ℕ) : RationalHomology g →ₗ[ℚ] Fin g ⊕ Fin g → ℚ :=
  LinearMap.pi (Sum.elim parallelCoord meridianCoord)

/-- **The transport is a bijection on connected diagrams.** -/
theorem bijOn_transport_connected (k : ℕ) :
    Set.BijOn
      (fun d => (Series.chiInverseSPhi ω rationalMeridian rationalParallel d).component k)
      (connectedStrutless g k : Set (JacobiSeries ℚ (Fin g ⊕ Fin g)))
      (Space.connectedPart (RationalHomology g) k :
        Set (SymplecticJacobi.Space (RationalHomology g))) := by
  refine Series.bijOn_chiInverseSPhi ω _ _ (colourCoord g) (fun i => funext fun j => ?_)
    (fun v => ?_) k
  · rcases i with i | i <;> rcases j with j | j <;>
      simp [colourCoord, meridianCoord_meridian, meridianCoord_parallel, parallelCoord_meridian,
        parallelCoord_parallel, Pi.single_apply]
  · refine LinearMap.congr_fun (f := ∑ i, ((LinearMap.proj i).comp (colourCoord g)).smulRight
      (Sum.elim rationalParallel rationalMeridian i)) (g := LinearMap.id)
      (hom_ext_rationalClasses (fun j => ?_) fun j => ?_) v |> fun h => by simpa using h
    all_goals simp [colourCoord, Fintype.sum_sum_type, meridianCoord_meridian,
      meridianCoord_parallel, parallelCoord_meridian, parallelCoord_parallel, ite_smul]

end FiniteTypeFoundations.CylinderLie

end
