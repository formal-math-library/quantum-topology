/-
The Milnor torsion from the torsion of a smooth Euler structure.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.CWComplex.MilnorTorsionPush

/-!
# The Milnor torsion from the torsion of a smooth Euler structure

The torsion of a smooth Euler structure of a closed connected manifold is read off a
triangulation.  As the Milnor torsions of two CW structures agree, its projection to the field
`Q(ℤ[H])`, `H = H₁(M) / Tors H₁(M)`, is a Milnor torsion for every finite CW structure on the
manifold.
-/

universe u

open AlgebraicTopology Topology.CWComplex

namespace SmoothEulerStructure.IsMaximalAbelianTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
  [ConnectedSpace M] [cw : Topology.CWComplex (Set.univ : Set M)]
  [fin : Topology.CWComplex.Finite (Set.univ : Set M)]

/-- The image of the torsion of a smooth Euler structure under an extension of
`ℤ[H₁(M)] → Q(ℤ[H])` to `Q(H₁(M))` is a Milnor torsion for every finite CW structure. -/
theorem isMilnorTorsion_of_comp_eq {e : SmoothEulerStructure I M} {ω : HomologyOrientation M}
    {q : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))}
    (hq : IsMaximalAbelianTorsion I e ω q)
    {g : FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) →+* _}
    (hg : g.comp (algebraMap _ _) = milnorHom M) : IsMilnorTorsion (X := M) (g q) := by
  obtain ⟨-, cw', fin', e', -, hq'⟩ := hq.1
  exact IsMilnorTorsion.of_structures cw' cw fin' fin
    (@Topology.CWComplex.IsMaximalAbelianTorsion.isMilnorTorsion_of_comp_eq M _ _ cw' fin' _ e' ω q
      hq' g hg)

/-- The projection of an integral torsion of a smooth Euler structure is a Milnor torsion for
every finite CW structure. -/
theorem isMilnorTorsion_milnorHom {e : SmoothEulerStructure I M} {ω : HomologyOrientation M}
    {x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))}
    (hx : IsMaximalAbelianTorsion I e ω (algebraMap _ _ x)) :
    IsMilnorTorsion (X := M) (milnorHom M x) := by
  obtain ⟨g, hg⟩ := exists_comp_algebraMap_eq_milnorHom M
  rw [← hg]
  exact isMilnorTorsion_of_comp_eq hx hg

end SmoothEulerStructure.IsMaximalAbelianTorsion
