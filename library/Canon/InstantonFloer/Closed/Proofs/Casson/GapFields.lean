/-
The primitive of the jump of the velocities.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.SideVelocity

/-!
# The primitive of the jump

On a flat open set the difference of two closed forms less a third with the same periods on
generating loops is the covariant derivative of a function vanishing at the base point: the gap
of a cut connection.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_jump_primitive`: the primitive.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The primitive of the jump.**  If the periods of `bU - bV` along generating loops are those
of `bz`, the jump less `bz` is the covariant derivative of a based function on the set. -/
theorem exists_jump_primitive {O : Set M} (hO : IsOpen O) [PathConnectedSpace O] {A : Form M}
    (hA : IsConnection A) (hflat : ∀ x ∈ O, ∀ a, starCurvature e A a x = 0) {bU bV bz : Form M}
    (hbU : IsConnection bU) (hbV : IsConnection bV) (hbz : IsConnection bz)
    (hcU : ∀ x ∈ O, ∀ a, starCovCurl e A bU a x = 0)
    (hcV : ∀ x ∈ O, ∀ a, starCovCurl e A bV a x = 0)
    (hcz : ∀ x ∈ O, ∀ a, starCovCurl e A bz a x = 0) (x₀ : O) {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    (hper : ∀ i, period e A bU ((p i).map continuous_subtype_val) -
        period e A bV ((p i).map continuous_subtype_val) =
      period e A bz ((p i).map continuous_subtype_val)) :
    ∃ ψ, ψ (x₀ : M) = 0 ∧ IsPrimitiveOn e A (bU - bV - bz) O ψ := by
  rw [show bU - bV - bz = bU + (-1 : ℝ) • bV + (-1 : ℝ) • bz by
    simp [sub_eq_add_neg]]
  refine exists_isPrimitiveOn_of_periods hA ((hbU.add (hbV.smul (-1))).add (hbz.smul (-1))) hO
    hflat (fun x hx a => ?_) x₀ hgen ?_
  · rw [starCovCurl_add_smul (hbU.add (hbV.smul (-1))) hbz, starCovCurl_add_smul hbU hbV,
      hcU x hx a, hcV x hx a, hcz x hx a]
    simp
  · rintro _ ⟨i, rfl⟩
    exact ⟨p i, rfl, hasZeroPeriod_jump hA hO hflat hbU hbV hbz hcU hcV hcz
      continuous_subtype_val (fun x => x.2) (p i) (hper i)⟩

end FarTopology.InstantonClosed.Casson

end
