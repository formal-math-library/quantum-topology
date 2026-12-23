/-
The boundary tori of a non-split, non-trivial link.
-/
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Knot.Menasco.BoundaryTori
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Slope.Realized.InjectiveTorus
import Canon.Lemmas.Diagram.ReidemeisterOfProjections
import Canon.Lemmas.Knot.TrivialLink

/-!
# Incompressibility of the boundary tori of a non-split link

For at least two components non-splitness makes every boundary torus π₁-injective in the complement;
for a knot it is the loop theorem, provided the knot is not trivial.

## Main results

* `Knot.Tube.isPi1Injective_boundaryTorus_knot`;
* `Knot.Tube.isPi1Injective_boundaryTorus_of_not_isSplitLink`.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold

namespace Knot.Tube

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The boundary torus of a tube of a knot that is not trivial is π₁-injective in the complement. -/
theorem isPi1Injective_boundaryTorus_knot {L : Link (𝓡 3) E3 1} (T : Tube L.toSphere)
    (hL : ¬ L.UnorientedEquivalent (trivialLink 1)) :
    Canon.IsPi1Injective (Subtype.val ⁻¹' T.boundaryTorus 0 : Set ↥L.toSphere.complement) := by
  have hK : ¬ L.toPeriodOneKnot.1.IsUnknot := fun h => hL
    (Link.equivalent_iff_isotopic_of_one.2 ((Link.isUnknot_toPeriodOne_iff.1 h).trans
      trivialLink_one_isotopic_unknot.symm)).unorientedEquivalent
  have hτ := T.isTube_solidTorus
  have hinj := Canon.Knot.isPi1Injective_boundaryTorus hK hτ
    (T.tubeCore_solidTorus.trans (Link.sphereImage_toPeriodOne L).symm)
  let S : Set ↥L.toSphere.complement := Subtype.val ⁻¹' T.boundaryTorus 0
  intro x
  set B := range (hτ.isTubeFamily.boundaryTorus ())
  have hX : T.exterior = Canon.knotExterior T.solidTorus := T.knotExterior_solidTorus.symm
  let ret : C(↥L.toSphere.complement, Canon.knotExterior T.solidTorus) :=
    (⟨_, (Homeomorph.setCongr hX).continuous⟩ : C(_, _)).comp T.exteriorRetraction
  have hret : ∀ y : S, (ret y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y.1.1 := fun y =>
    congrArg Subtype.val
      (T.exteriorRetraction_exteriorInclusion ⟨y.1.1, T.boundaryTorus_subset_exterior 0 y.2⟩)
  have hB : ∀ z, z ∈ B ↔ (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 := by
    intro z
    rw [T.boundaryTorus_eq_circleTube_image]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, (p.2 : ℂ)), ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe p.2)⟩, rfl⟩
    · rintro ⟨⟨u, w⟩, ⟨-, hw⟩, hz⟩
      exact ⟨(u, ⟨w, hw⟩), Subtype.ext hz⟩
  let a : C(S, B) := ⟨fun y => ⟨ret y, (hB _).2 (by rw [hret]; exact y.2)⟩, by fun_prop⟩
  let b : C(B, S) := ⟨fun z => ⟨⟨z.1.1, T.exterior_subset_coe_complement
    (T.boundaryTorus_subset_exterior 0 ((hB _).1 z.2))⟩, (hB _).1 z.2⟩, by fun_prop⟩
  have ha : Injective (FundamentalGroup.map a x) :=
    Canon.fundamentalGroup_map_injective_of_comp (g := b) (by
      rw [show b.comp a = ContinuousMap.id S from
        ContinuousMap.ext fun y => Subtype.ext (Subtype.ext (hret y))]
      exact Canon.fundamentalGroup_map_id_injective x)
  refine Canon.fundamentalGroup_map_injective_of_comp (g := ret) fun p q h => ?_
  have hc : ret.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(S, ↥L.toSphere.complement)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, Canon.knotExterior T.solidTorus)).comp a :=
    rfl
  rw [hc, Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at h
  exact ha (hinj (a x) h)

/-- In the complement of a non-split link, which if a knot is not trivial, every boundary torus of a
tube is π₁-injective. -/
theorem isPi1Injective_boundaryTorus_of_not_isSplitLink {n : ℕ} {L : Link (𝓡 3) E3 n}
    (T : Tube L.toSphere) (hn : 0 < n) (hs : ¬ L.IsSplitLink)
    (hu : n = 1 → ¬ L.UnorientedEquivalent (trivialLink n)) (i : Fin n) :
    Canon.IsPi1Injective (Subtype.val ⁻¹' T.boundaryTorus i : Set ↥L.toSphere.complement) := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact T.isPi1Injective_boundaryTorus_knot (hu rfl)
  · exact T.isPi1Injective_boundaryTorus_complement h2 (L.isIrreducible_complement hn hs) i

end Knot.Tube

end
