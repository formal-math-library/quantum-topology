import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.MappingTorusWang
import Canon.Lemmas.SingularHomology.SphereClass
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# The third Betti number of the twisted sphere bundle over the circle

The mapping torus of the reflection `x₂ ↦ -x₂` of the unit sphere of `ℝ³` is the non-orientable
sphere bundle over the circle.  Its third integral homology vanishes, so its third Betti number
is zero (`MappingTorusB.IsPresentation.bettiNumber_three_reflection`): by the Wang sequence of
the mapping torus (`MappingTorusB.IsPresentation.subsingleton_homology_succ`) it is enough that
the third homology of the sphere vanishes and that the reflection fixes no class of the second
homology other than zero.

The reflection acts by `-1` on the second homology of the sphere
(`AlgebraicTopology.homologyMap_reflection_sphere`).  This is read off the octahedral
triangulation: the reflection carries the face in an octant to the face in the octant with the
third sign changed (`AlgebraicTopology.comp_octahedronFace_of_reflection`), whose coefficient in
the cycle of the triangulation is the opposite one, and the class of that cycle generates the
second homology.
-/

open CategoryTheory AlgebraicTopology Metric

namespace AlgebraicTopology

/-- The reflection `x₂ ↦ -x₂` of the unit sphere of `ℝ³` carries the face of the octahedral
triangulation in the octant of the signs `s` to the face in the octant with the third sign
changed. -/
theorem comp_octahedronFace_of_reflection
    (ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hρ : ∀ x, (ρ x : EuclideanSpace ℝ (Fin 3)) 0 = x.1 0 ∧ (ρ x).1 1 = x.1 1 ∧
      (ρ x).1 2 = -x.1 2) (s : Fin 3 → ℤˣ) :
    ρ.comp (octahedronFace s) = octahedronFace (Function.update s 2 (-s 2)) := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  have hn : ‖octahedronPoint (Function.update s 2 (-s 2)) t‖ = ‖octahedronPoint s t‖ := by
    have h := norm_octahedronPoint_sq (Function.update s 2 (-s 2)) t
    rw [← norm_octahedronPoint_sq s t] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  obtain ⟨h0, h1, h2⟩ := hρ (octahedronFace s t)
  ext a
  rw [ContinuousMap.comp_apply, octahedronFace_apply, hn]
  fin_cases a
  · exact h0.trans (by rw [octahedronFace_apply]; rfl)
  · exact h1.trans (by rw [octahedronFace_apply]; rfl)
  · refine h2.trans ?_
    rw [octahedronFace_apply]
    simp

/-- **The reflection of the sphere acts by `-1` on its second homology.**  The reflection
`x₂ ↦ -x₂` of the unit sphere of `ℝ³` exchanges the faces of the octahedral triangulation in
pairs of octants of opposite signs, so it sends the cycle of the triangulation, whose class
generates the second homology, to its negative. -/
theorem homologyMap_reflection_sphere
    (ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hρ : ∀ x, (ρ x : EuclideanSpace ℝ (Fin 3)) 0 = x.1 0 ∧ (ρ x).1 1 = x.1 1 ∧
      (ρ x).1 2 = -x.1 2)
    (x : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).homology 2) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ ρ) 2).hom x = -x := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  -- the cycle of the octahedral triangulation and its class
  obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero _ d_sum_octahedronFace
  have hsurf : IsSurfaceClass (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (((singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).homologyπ 2).hom z) :=
    IsSurfaceClass.of_fintype inferInstance
      (exists_planeChart_of_homeomorph
        (Homeomorph.Set.univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm
        fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) y, mem_chart_source _ y⟩)
      octahedronFace (fun s => ∏ a, s a)
      (fun s => ((octahedronFace s).continuous.isClosedEmbedding
        (octahedronFace_injective s)).isEmbedding)
      iUnion_range_octahedronFace disjoint_octahedronFace
      octahedronFace_comp_stdFace_eq_or_disjoint z hz rfl
  obtain ⟨hc, hcl⟩ := cycleClass_iCycles
    (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) 2 z
  rw [hz] at hc hcl
  -- the reflection sends the cycle to its negative
  have hchain : ((singularChainMap ℤ ρ).f 2).hom
      (∑ s : Fin 3 → ℤˣ, (((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) • simplexChain (octahedronFace s)) =
        -∑ s : Fin 3 → ℤˣ, (((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) • simplexChain (octahedronFace s) := by
    have hinv : Function.Involutive fun s : Fin 3 → ℤˣ => Function.update s 2 (-s 2) := by
      intro s
      simp
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv hinv.toPerm _ _ fun s => ?_
    have hprod : (∏ a, Function.update s 2 (-s 2) a) = -∏ a, s a := by
      simp [Fin.prod_univ_three, Function.update]
    rw [map_zsmul, map_simplexChain, comp_octahedronFace_of_reflection ρ hρ,
      Function.Involutive.coe_toPerm, hprod, Units.val_neg, neg_zsmul, neg_neg]
  have hcls : (HomologicalComplex.homologyMap (singularChainMap ℤ ρ) 2).hom
      (((singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).homologyπ 2).hom z) =
        -((singularChainComplexB ℤ
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).homologyπ 2).hom z := by
    rw [← hcl, homologyMap_cycleClass ℤ _ 2 _ hc, hchain, cycleClass_neg ℤ 2 _ hc]
  -- the classes that the reflection sends to their negatives form a subgroup, which contains
  -- the class of the triangulation, a generator
  let S : AddSubgroup
      ((singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).homology 2) :=
    ((HomologicalComplex.homologyMap (singularChainMap ℤ ρ) 2).hom.toAddMonoidHom +
      AddMonoidHom.id _).ker
  have hS : ∀ y, y ∈ S ↔ (HomologicalComplex.homologyMap (singularChainMap ℤ ρ) 2).hom y = -y :=
    fun y => ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by
      change (HomologicalComplex.homologyMap (singularChainMap ℤ ρ) 2).hom y + y = 0
      rw [h, neg_add_cancel]⟩
  obtain ⟨g, hgen, hg⟩ := exists_isSurfaceClass_sphere_iff
  have hgS : g ∈ S := by
    rcases (hg _).1 hsurf with h | h
    · exact h ▸ (hS _).2 hcls
    · have h1 := S.neg_mem ((hS _).2 hcls)
      have h2 : g = -((singularChainComplexB ℤ
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).homologyπ 2).hom z := by
        rw [h]
        exact (neg_neg g).symm
      exact h2 ▸ h1
  obtain ⟨m, hm⟩ := hgen x
  exact (hS x).1 (hm ▸ S.zsmul_mem hgS m)

end AlgebraicTopology

namespace MappingTorusB.IsPresentation

variable {M : Type} [TopologicalSpace M]
  (ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  (hρ : ∀ x, ((ρ x : EuclideanSpace ℝ (Fin 3)) 0 = x.1 0 ∧ (ρ x).1 1 = x.1 1 ∧
    (ρ x).1 2 = -x.1 2))
  {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hq : MappingTorusB.IsPresentation ρ q)

include hρ hq

/-- A space presented as the mapping torus of the reflection `x₂ ↦ -x₂` of the unit sphere of `ℝ³`
has trivial third integral homology: the third homology of the sphere vanishes and the reflection,
acting by `-1` on the second homology `ℤ` of the sphere, fixes no class other than zero. -/
theorem subsingleton_homology_three_reflection :
    Subsingleton ((singularChainComplexB ℤ M).homology (2 + 1)) := by
  have hS3 : Subsingleton ((singularChainComplexB ℤ
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).homology (2 + 1)) :=
    subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift ℤ)) (k := 3)
      (d := 2) (by norm_num) (by norm_num)
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ))
    (d := 2) (by norm_num)
  refine hq.subsingleton_homology_succ 2 hS3 fun z hz => ?_
  -- a class `z` with `-z = z` in a group isomorphic to `ℤ` is zero
  have h1 : -z = z := (homologyMap_reflection_sphere _ hρ z).symm.trans hz
  have h2 : -e z = e z := (map_neg e z).symm.trans (congrArg e h1)
  have h3 : (e z).down = 0 := by
    have h4 := congrArg ULift.down h2
    rw [ULift.neg_down] at h4
    omega
  exact e.injective ((ULift.ext _ _ h3).trans (map_zero e).symm)

/-- **The twisted sphere bundle over the circle has vanishing third Betti number.** -/
theorem bettiNumber_three_reflection : AlgebraicTopology.bettiNumber 3 M = 0 :=
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
      hq.subsingleton_homology_three_reflection ρ hρ
  bettiNumber_eq_zero_of_subsingleton 3 M

end MappingTorusB.IsPresentation
