/-
Instanton homology as the sum of its parts in the eight degrees.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.GradedHomology

/-!
# Homology as the sum of its parts

A cycle of one degree is a cycle, so each part of the homology of a complex graded modulo eight maps
to the whole homology.  The sum of these maps is an isomorphism, and its inverse is the splitting
which sends the class of a homogeneous cycle to its class in its own degree.

* `FurtherProofs.InstantonDegrees.partMap`: the map from the part of one degree.
* `FurtherProofs.InstantonDegrees.bijective_partSum`: their sum is an isomorphism.
* `FurtherProofs.InstantonDegrees.exists_splitting`: the splitting of instanton homology.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonDegrees

section Algebra

variable {α : Type*} (D : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)) (dg : α → ZMod 8)

/-- The map from the part of degree `j` of the homology to the homology: a cycle of degree `j` goes
to its class. -/
def partMap (j : ZMod 8) : degreeHomology D (gradedPart dg) j →+ endomorphismHomology D :=
  QuotientAddGroup.map _ _
    (AddSubgroup.inclusion fun _ hx => hx.2 :
      (gradedPart dg j ⊓ D.ker : Submodule ℤ (α →₀ ℤ)).toAddSubgroup →+ D.ker.toAddSubgroup) <| by
    rintro x ⟨u, -, hu⟩
    exact ⟨u, hu⟩

/-- The sum of the maps from the parts. -/
def partSum : ((j : ZMod 8) → degreeHomology D (gradedPart dg) j) →+ endomorphismHomology D :=
  ∑ j, (partMap D dg j).comp (Pi.evalAddMonoidHom _ j)

/-- The sum takes a family with one member other than zero to the class of that member. -/
theorem partSum_single (j : ZMod 8) (y : degreeHomology D (gradedPart dg) j) :
    partSum D dg (Pi.single j y) = partMap D dg j y := by
  simp only [partSum, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
    Pi.evalAddMonoidHom_apply]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero]) (by simp),
    Pi.single_eq_same]

/-- The sum takes a family of cycles to the class of their sum. -/
theorem partSum_mk (z : (j : ZMod 8) → (gradedPart dg j ⊓ D.ker : Submodule ℤ (α →₀ ℤ))) :
    partSum D dg (fun j => (QuotientAddGroup.mk (z j) : degreeHomology D (gradedPart dg) j)) =
      (QuotientAddGroup.mk ⟨∑ j, (z j).1, Submodule.sum_mem _ fun j _ => (z j).2.2⟩ :
        endomorphismHomology D) := by
  let q := QuotientAddGroup.mk' (D.range.toAddSubgroup.addSubgroupOf D.ker.toAddSubgroup)
  have h : ∑ j, q ⟨(z j).1, (z j).2.2⟩ = q (∑ j, ⟨(z j).1, (z j).2.2⟩) := (map_sum q _ _).symm
  simp only [partSum]
  refine h.trans (congrArg q (Subtype.ext ?_))
  simp

variable {D dg} (hD : ∀ j, (gradedPart dg (j + 1)).map D ≤ gradedPart dg j)
include hD

/-- **The homology is the sum of its parts** if the endomorphism lowers the degree by one. -/
theorem bijective_partSum : Function.Bijective (partSum D dg) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun c => ?_⟩
  · choose z hz using fun j => QuotientAddGroup.mk_surjective (y j)
    obtain rfl : (fun j => QuotientAddGroup.mk (z j)) = y := funext hz
    rw [partSum_mk] at hy
    obtain ⟨u, hu : D u = ∑ j, (z j).1⟩ := (QuotientAddGroup.eq_zero_iff _).1 hy
    funext i
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨component dg (i + 1) u, component_mem dg _ u, ?_⟩
    change D (component dg (i + 1) u) = (z i).1
    rw [← component_map hD, hu, map_sum, Finset.sum_eq_single i _ (by simp)]
    · rw [component_of_mem dg (z i).2.1, if_pos rfl]
    · exact fun j _ hj => by rw [component_of_mem dg (z j).2.1, if_neg hj]
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨_, (partSum_mk D dg fun j => ⟨component dg j x.1, component_mem dg j x.1,
      map_component_eq_zero hD x.2 j⟩).trans (congrArg _ (Subtype.ext ?_))⟩
    exact sum_component dg x.1

/-- **The splitting of the homology**, the inverse of the sum: the class of a cycle of degree `j`
has its class in degree `j` as its only component. -/
theorem exists_splitting_of_eq {deg : ZMod 8 → Submodule ℤ (α →₀ ℤ)} (hdeg : deg = gradedPart dg) :
    ∃ Φ : endomorphismHomology D ≃+ ((j : ZMod 8) → degreeHomology D deg j),
      ∀ j (x : deg j) (hx : D x = 0),
        Φ (QuotientAddGroup.mk ⟨x, hx⟩) = Pi.single j (QuotientAddGroup.mk ⟨x, x.2, hx⟩) := by
  subst hdeg
  exact ⟨(AddEquiv.ofBijective (partSum D dg) (bijective_partSum hD)).symm, fun j x hx =>
    (AddEquiv.symm_apply_eq _).2 (partSum_single D dg j (QuotientAddGroup.mk ⟨x, x.2, hx⟩)).symm⟩

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {e : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}

/-- **Instanton homology splits by degrees** where every class has a degree and the differential
lowers it by one. -/
theorem exists_splitting (d : OrientationData P π)
    (h : ∀ a : IrreducibleCriticalClass P π, ∃ j, HasDegree a j)
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) :
    ∃ Φ : homology d ≃+ ((j : ZMod 8) → gradedHomology d j),
      ∀ j (x : degreePart d j) (hx : differential d x = 0),
        Φ (QuotientAddGroup.mk ⟨x, hx⟩) = Pi.single j (QuotientAddGroup.mk ⟨x, x.2, hx⟩) := by
  obtain ⟨dg, -, hdg⟩ := exists_degreePart_eq h
  exact exists_splitting_of_eq (by simpa only [hdg d] using hd) (hdg d)

end FurtherProofs.InstantonDegrees

end
