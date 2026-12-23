import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.OriginClosedImmersion
import Canon.DerivedGeometry.ClosedSupport
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.MapOfAlgebraEdge
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointValues
import Canon.Lemmas.InfinityCat.UnitObjectExists

/-!
# Left adjoints at the origin of the line

Given that pullback along a closed immersion has a fully faithful left adjoint onto the D-modules
killed on the complement, the map of the origin of the line has a left adjoint, and each of its
left adjoints sends every unit object to any D-module that is killed on a complement of the origin
and has a unit object as pullback to the origin.

## Main results

* `DerivedGeometry.exists_origin_leftAdjoint`
* `DerivedGeometry.exists_isInvertibleEdge_origin`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [Field k] [Algebra ℚ k]

omit [Algebra ℚ k] in
variable (k) in
/-- Evaluation of polynomials at the origin is a map to the ground algebra. -/
theorem exists_originEvaluation :
    ∃ ε : (polynomialDGAlgebra k 1).1 ⟶ groundAlgebra k,
      ∀ p : MvPolynomial (Fin 1) k, ε.hom.toAlgHom p = MvPolynomial.constantCoeff p :=
  ⟨ObjectProperty.homMk
    { toAlgHom := MvPolynomial.aeval fun _ => 0
      map_mem := fun {n x} hx => by
        by_cases hn : n = 0
        · subst hn
          simp [groundDeg]
        · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hx, map_zero]
          exact zero_mem _
      map_d := fun _ => map_zero _ },
    fun p => (MvPolynomial.aeval_zero' p).trans (Algebra.algebraMap_self_apply _)⟩

/-- A map of animated algebras to the line's origin gives a map of spectra whose pullback of
D-modules has a left adjoint, and unit objects exist on the origin. -/
theorem exists_origin_leftAdjoint
    (hclosed : ∀ (X Z U : Prestack k) (i : Z ⟶ X) (j : U ⟶ X),
      IsClosedImmersionWithComplement i j →
        ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
          IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
            essentialImage L = dmodKilledBy j)
    (e : SSet.Edge ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))
      ((toAnimated k).app _ (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩))) :
    (∃ (o : Spec ((toAnimated k).app _
          (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)) ⟶
        Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
      (L : (DMod _ : SSet.{u + 1}) ⟶ DMod _),
      IsMapOfAlgebraEdge e o ∧ IsLeftAdjoint L (underlyingPullback (deRhamMap o))) ∧
    ∀ Y : Prestack k, ∃ (v : (DMod Y : SSet.{u + 1}) _⦋0⦌) (h : _),
      SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (deRham Y), h⟩ v := by
  refine ⟨?_, fun Y => ?_⟩
  · obtain ⟨o, ho⟩ := exists_isMapOfAlgebraEdge e
    obtain ⟨U, j, hj⟩ := exists_isClosedImmersionWithComplement_line k o
    obtain ⟨L, hL, -, -⟩ := hclosed _ _ _ o j hj
    exact ⟨o, L, ho, hL⟩
  · have := quasicategory_dgAlgebra k
    let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, qcohProj (deRham Y),
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (deRham Y)⟩
    obtain ⟨v, hv⟩ := C.exists_unit_object
    exact ⟨v, C.isSymmetricMonoidal, hv⟩

/-- A D-module on the line that every complement of the origin `o` kills and whose pullback along
`o` is a unit object is the value of every left adjoint of that pullback at every unit object. -/
theorem exists_isInvertibleEdge_origin
    (hclosed : ∀ (X Z U : Prestack k) (i : Z ⟶ X) (j : U ⟶ X),
      IsClosedImmersionWithComplement i j →
        ∃ L : (DMod Z : SSet.{u + 1}) ⟶ DMod X,
          IsLeftAdjoint L (underlyingPullback (deRhamMap i)) ∧ InfinityCat.IsFullyFaithful L ∧
            essentialImage L = dmodKilledBy j)
    (o : Spec ((toAnimated k).app _
          (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)) ⟶
        Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))))
    {M : (DMod (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))) :
      SSet.{u + 1}) _⦋0⦌}
    (hkilled : ∀ (U : Prestack k) (j : U ⟶ _), IsClosedImmersionWithComplement o j →
      M ∈ (dmodKilledBy j).obj (op ⦋0⦌))
    (hfibre : ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (deRham _), h⟩
      ((underlyingPullback (deRhamMap o)).app _ M))
    {L : (DMod _ : SSet.{u + 1}) ⟶ DMod _}
    (hL : IsLeftAdjoint L (underlyingPullback (deRhamMap o)))
    {v : (DMod (Spec ((toAnimated k).app _
      (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩))) : SSet.{u + 1}) _⦋0⦌}
    (hv : ∃ h, SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (deRham _), h⟩ v) :
    ∃ e : SSet.Edge (L.app _ v) M, SSet.IsInvertibleEdge _ e.edge := by
  obtain ⟨U, j, hj⟩ := exists_isClosedImmersionWithComplement_line k o
  obtain ⟨L', hL', hff, himg⟩ := hclosed _ _ _ o j hj
  obtain ⟨h₁, hM⟩ := hfibre
  obtain ⟨h₂, hv⟩ := hv
  have := quasicategory_qcoh (deRham (Spec ((toAnimated k).app _
    (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩))))
  have := quasicategory_qcoh (deRham (Spec ((toAnimated k).app _
    (algebraVertex (polynomialDGAlgebra k 1)))))
  obtain ⟨e, he⟩ := hL.exists_edge_app_of_mem_essentialImage hL' hff
    (himg.symm ▸ hkilled U j hj) (SymmetricMonoidalInfinityCategory.IsUnitObject.nonempty_iso hM hv)
  exact ⟨e, (SSet.isInvertibleEdge_iff_isIso_homMk e).2 ((isInvertibleEdge_iff_isIso_class e).1 he)⟩

end DerivedGeometry

end
