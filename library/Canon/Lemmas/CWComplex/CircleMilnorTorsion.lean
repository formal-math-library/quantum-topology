/-
The Milnor torsions of the circle.
-/
import Canon.AlgebraicTopology.MilnorTorsion
import Canon.Lemmas.Covering.MaximalAbelianBasic
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.EulerStructure.CircleValue
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Lemmas.EulerStructure.TorsionFamily
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The Milnor torsions of the circle

The circle `ℝ / ℤ`, with one vertex and one edge, has a Milnor torsion, and each of its Milnor
torsions is `± g (t - 1)⁻¹`, where `t ≠ 1` is the image in `Q(ℤ[H])` of the class of winding
number `1` and `g` is the image of a homology class.  In particular none of them is `0`.

These facts are stated with the homomorphism `Topology.CWComplex.milnorHom`, and
`Topology.CWComplex.milnorHom_of_ofAdd` gives its value on a homology class.
-/

universe u

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set UnitAddCircle

namespace Topology.CWComplex

/-- The homomorphism `ℤ[H₁(X)] → Q(ℤ[H])` sends a homology class `c` to the element of
`H = H₁(X) / Tors H₁(X)` given by the class of `c`. -/
theorem milnorHom_of_ofAdd {X : Type u} [TopologicalSpace X]
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    milnorHom X (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd c)) =
      algebraMap (MonoidAlgebra ℤ (Multiplicative
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) ⧸
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))))) _
        (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (QuotientAddGroup.mk c))) := by
  unfold milnorHom
  rw [RingHom.comp_apply]
  congr 1
  simp [MonoidAlgebra.of_apply]

/-- A finite connected CW complex with a maximal abelian covering has a Milnor torsion. -/
theorem exists_isMilnorTorsion_of_isMaximalAbelianCovering {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] [T2Space X] [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)] {E : Type u}
    [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) :
    ∃ τ, IsMilnorTorsion (X := X) τ := by
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  have hcell : ∀ n, _root_.Finite (cell (Set.univ : Set X) n) := fun n =>
    FiniteType.finite_cell n
  obtain ⟨t, ht⟩ := f.exists_isTorsion hp.1.toMultiplicative (milnorHom X) (fun _ _ => 1)
    (fun n => (Finite.equivFin (cell (Set.univ : Set X) n)).symm)
  exact ⟨t, E, _, _, p, hp, f, _, _, _, ht⟩

section Circle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.finite_cwComplex

/-- The circle `ℝ / ℤ`, with one vertex and one edge, has a Milnor torsion. -/
theorem exists_isMilnorTorsion_unitAddCircle :
    ∃ τ, IsMilnorTorsion (X := UnitAddCircle) τ := by
  obtain ⟨E, _, _, p, hp⟩ :=
    Topology.CWComplex.exists_isMaximalAbelianCovering (X := UnitAddCircle)
  exact exists_isMilnorTorsion_of_isMaximalAbelianCovering hp

/-- The image in `Q(ℤ[H])` of the class of winding number `1` of the circle is not `1`: this
class generates `H₁(S¹) ≅ ℤ`, which has no torsion. -/
theorem milnorHom_unitAddCircle_generator_ne_one :
    milnorHom UnitAddCircle
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) ≠ 1 := by
  intro h
  rw [milnorHom_of_ofAdd] at h
  have h1 := IsFractionRing.injective _ _ (h.trans (map_one (algebraMap _ _)).symm)
  have h2 := MonoidAlgebra.of_injective (h1.trans (map_one (MonoidAlgebra.of ℤ _)).symm)
  have h3 : (QuotientAddGroup.mk (homologyOneEquiv.symm 1) :
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) = 0 := h2
  rw [QuotientAddGroup.eq_zero_iff] at h3
  obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h3
  have h4 := congrArg homologyOneEquiv hn0
  rw [map_nsmul, LinearEquiv.apply_symm_apply, map_zero] at h4
  simp at h4
  omega

/-- Every Milnor torsion of the circle is `± g (t - 1)⁻¹`, for the image `g` of a homology
class and the image `t` of the class of winding number `1`. -/
theorem IsMilnorTorsion.exists_eq_unitAddCircle {τ}
    (h : IsMilnorTorsion (X := UnitAddCircle) τ) :
    ∃ (s : ℤˣ) (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)),
      τ = ((s : ℤ) : FractionRing (MonoidAlgebra ℤ (Multiplicative
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ⧸
          AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)))))) *
        milnorHom UnitAddCircle (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) *
        (milnorHom UnitAddCircle
          (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹ := by
  obtain ⟨E, _, _, p, hp, hτ⟩ := h
  exact exists_eq_of_isReidemeisterTorsion hp (milnorHom UnitAddCircle) hτ

/-- No Milnor torsion of the circle is `0`: its complex over `Q(ℤ[H])` is acyclic. -/
theorem IsMilnorTorsion.ne_zero_unitAddCircle {τ}
    (h : IsMilnorTorsion (X := UnitAddCircle) τ) : τ ≠ 0 := by
  obtain ⟨s, g, rfl⟩ := h.exists_eq_unitAddCircle
  have h1 : (((s : ℤ) : FractionRing (MonoidAlgebra ℤ (Multiplicative
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))))))) ≠ 0 :=
    (s.isUnit.map (Int.castRingHom _)).ne_zero
  have h2 : milnorHom UnitAddCircle (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd g)) ≠ 0 :=
    (((Group.isUnit (Multiplicative.ofAdd g)).map (MonoidAlgebra.of ℤ _)).map
      (milnorHom UnitAddCircle)).ne_zero
  have h3 : (milnorHom UnitAddCircle
      (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (homologyOneEquiv.symm 1))) - 1)⁻¹ ≠ 0 :=
    inv_ne_zero (sub_ne_zero.2 milnorHom_unitAddCircle_generator_ne_one)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

end Circle

end Topology.CWComplex
