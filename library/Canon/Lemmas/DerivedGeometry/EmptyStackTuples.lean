import Canon.Lemmas.DerivedGeometry.EmptyStack
import Canon.Lemmas.DerivedGeometry.PerfectExamples.ZeroStack
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.ContractibleFibresTrivial

/-!
# Tuples of sheaves on the derived stack of a scheme without points

A symmetric monoidal infinity-category with contractible underlying infinity-category is pointed
finite sets up to equivalence.  Modules over an algebra with zero components form one, so that this
holds for sheaves and D-modules on a prestack all of whose points lie over such algebras, and the
derived stack of a scheme without points is one.

## Main results

* `DerivedGeometry.Prestack.trivialFibrations_qcohProj_of_zero`: tuples of sheaves.
* `DerivedGeometry.subsingleton_piZero_of_isUniversalMapTo`: the stack of a scheme without points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits SSet
  InfinityCat AlgebraicGeometry

noncomputable section

namespace InfinityCat

/-- A product of contractible simplicial sets is contractible. -/
theorem trivialFibrations_toUnit_piObj {n : ℕ} (X : Fin n → SSet.{u})
    (h : ∀ j, trivialFibrations (toUnit (X j))) : trivialFibrations (toUnit (∏ᶜ X)) :=
  fun A B i hi => ⟨fun {f _} _ => by
    have (j : Fin n) : HasLiftingProperty i (toUnit (X j)) := h j i hi
    have sq (j : Fin n) : CommSq (f ≫ Pi.π X j) i (toUnit (X j)) (toUnit B) :=
      ⟨toUnit_unique _ _⟩
    exact ⟨⟨⟨Pi.lift fun j => (sq j).lift, Pi.hom_ext _ _ fun j => by simp,
      toUnit_unique _ _⟩⟩⟩⟩

/-- A symmetric monoidal infinity-category with contractible underlying infinity-category is a
trivial fibration over pointed finite sets. -/
theorem IsSymmetricMonoidal.trivialFibrations_of_contractible {X : SSet.{u}} {q : X ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) (h : trivialFibrations (toUnit (underlying q : SSet.{u}))) :
    trivialFibrations q := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine hq.isCoCartesianFibration.trivialFibrations_of_contractible fun y => ?_
  obtain ⟨n, rfl⟩ : ∃ n, y = NFin.pt n :=
    ⟨(y : ComposableArrows FinPtd.{u} 0).left.card, ComposableArrows.ext₀ rfl⟩
  obtain ⟨F, -, hF⟩ := hq.segal n
  exact hF.trivialFibrations_toUnit (trivialFibrations_toUnit_piObj _ fun _ => h)

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

section Sheaves

variable [Algebra ℚ k]

/-- The tuples of modules over an algebra with zero components are pointed finite sets. -/
theorem trivialFibrations_modProj_of_zero (R : (DGAlgebra k) _⦋0⦌)
    (hR : Subsingleton ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ R)).obj (0 : Fin 1))) : trivialFibrations (modProj R) := by
  obtain ⟨R, rfl⟩ := CoherentNerve.exists_eq_vertexOf R
  obtain ⟨y, hy, hd⟩ := exists_d_eq_one (R := R) hR
  exact (isSymmetricMonoidal_modProj R).trivialFibrations_of_contractible
    (trivialFibrations_toUnit_moduleCategory hy hd)

/-- On a prestack all of whose points lie over algebras with zero components the tuples of sheaves
are pointed finite sets. -/
theorem Prestack.trivialFibrations_qcohProj_of_zero {Y : Prestack k}
    (hY : ∀ y : Y.points _⦋0⦌,
      Subsingleton ((animatedAlgebras.piZeroChain (Y.proj.app _ y)).obj (0 : Fin 1))) :
    trivialFibrations (Prestack.qcohProj Y) := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  refine (isCoCartesianFibration_moduleFamilyProj (k := k)).trivialFibrations_sectionsProj_of_contractible
    (P := fun s => Subsingleton ((animatedAlgebras.piZeroChain
      ((toAnimated k).app _ s.1)).obj (0 : Fin 1)))
    (fun e h => subsingleton_piZero_of_edge (e.map (fst _ _ ≫ toAnimated k)) h) (fun s hs => ?_) _
    fun v => ?_
  · obtain ⟨R, b⟩ := s
    have h := MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (fibreIsoOfIsPullback (Prestack.isPullback_mod R) b).inv _ (MorphismProperty.rlp_of_isIso _ _)
      (trivialFibrations_toUnit_fibre (trivialFibrations_modProj_of_zero R hs) b)
    rw [comp_toUnit] at h
    have e : (lift (SSet.const R) (𝟙 NFin.{u + 1}) : _ ⟶ DGAlgebra k ⊗ _).app _ b = (R, b) :=
      Prod.ext (SSet.const_app_vertex R b) rfl
    rwa [e] at h
  · obtain ⟨⟨⟨a, b⟩, hab⟩, w⟩ := v
    show Subsingleton ((animatedAlgebras.piZeroChain ((toAnimated k).app _ b)).obj (0 : Fin 1))
    rw [← show Y.proj.app _ a = (toAnimated k).app _ b from hab]
    exact hY a

omit [Algebra ℚ k] in
/-- If the points of a prestack lie over algebras with zero components, so do those of its de Rham
prestack: a ring with zero reduction is zero. -/
theorem Prestack.subsingleton_piZero_deRham {Y : Prestack k}
    (hY : ∀ y : Y.points _⦋0⦌,
      Subsingleton ((animatedAlgebras.piZeroChain (Y.proj.app _ y)).obj (0 : Fin 1)))
    (y : (Prestack.deRham Y).points _⦋0⦌) :
    Subsingleton ((animatedAlgebras.piZeroChain
      ((Prestack.deRham Y).proj.app _ y)).obj (0 : Fin 1)) := by
  obtain ⟨⟨y, A⟩, hA⟩ := y
  have h := hY y
  rw [show Y.proj.app _ y = (animatedAlgebras.reducedPoints k).app _ A from hA] at h
  let R := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  obtain ⟨e⟩ := nonempty_piZero_ofAlgebraFunctor_equiv ((CommAlgCat.nilradicalReduction k).obj R)
  have hR : (animatedAlgebras.reducedPoints k).app _ A = (animatedAlgebras.ofAlgebraFunctor k).app
      (op ⦋0⦌) (nerveEquiv.symm ((CommAlgCat.nilradicalReduction k).obj R)) :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)
  rw [hR] at h
  have h' : Subsingleton (R ⧸ nilradical R) := e.symm.subsingleton
  have h₁ : (1 : R) ∈ nilradical R := by
    rw [Ideal.Quotient.subsingleton_iff.1 h']
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := mem_nilradical.1 h₁
  exact subsingleton_of_zero_eq_one (hn.symm.trans (one_pow n))

end Sheaves

/-- The points of a scheme without points lie over zero rings. -/
theorem subsingleton_piZero_schemeOrdinaryPoints {X : Over (Spec (CommRingCat.of k))}
    [IsEmpty X.left] (x : ((schemeOrdinaryPoints k).obj X).left _⦋0⦌) :
    Subsingleton ((animatedAlgebras.piZeroChain
      (((schemeOrdinaryPoints k).obj X).hom.app (op ⦋0⦌) x)).obj (0 : Fin 1)) := by
  obtain ⟨⟨R, a⟩, rfl⟩ := nerveEquiv.symm.surjective x
  have : IsEmpty (PrimeSpectrum R) := Function.isEmpty (β := X.left) a.left
  have hR : Subsingleton R := PrimeSpectrum.isEmpty_iff_subsingleton.1 this
  obtain ⟨e⟩ := nonempty_piZero_ofAlgebraFunctor_equiv R
  have := e.subsingleton
  have h : ((schemeOrdinaryPoints k).obj X).hom.app (op ⦋0⦌) (nerveEquiv.symm ⟨R, a⟩) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm R) :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl)
  rwa [h]

/-- The points of the derived stack of a scheme without points lie over algebras with zero
components. -/
theorem subsingleton_piZero_of_isUniversalMapTo {X : Over (Spec (CommRingCat.of k))}
    [IsEmpty X.left] {Y : Over (animatedAlgebras k)} {η : (schemeOrdinaryPoints k).obj X ⟶ Y}
    (hη : IsUniversalMapTo IsDerivedStack η) (y : Y.left _⦋0⦌) :
    Subsingleton ((animatedAlgebras.piZeroChain (Y.hom.app (op ⦋0⦌) y)).obj (0 : Fin 1)) := by
  obtain ⟨φ⟩ := nonempty_hom_zeroLocus (T := (schemeOrdinaryPoints k).obj X)
    subsingleton_piZero_schemeOrdinaryPoints
  obtain ⟨-, -, G, -⟩ := hη.2.2 (zeroLocus k) (leftFibrations_zeroLocus k) isDerivedStack_zeroLocus
  let s := G.app (op ⦋0⦌) ((overSHomPrecomp φ (zeroLocus k)).app _
    ((overSHomId (zeroLocus k)).app (op ⦋0⦌) PUnit.unit))
  have h := vertex_mem_fullSubcomplex_iff_pred _ _ |>.1 (s.1.app (op ⦋0⦌) (𝟙 _) y).2
  have e : Y.hom.app (op ⦋0⦌) y = (zeroLocus k).hom.app (op ⦋0⦌) (s.1.app (op ⦋0⦌) (𝟙 _) y) :=
    (ConcreteCategory.congr_hom (s.2 (op ⦋0⦌) (𝟙 _)) y).symm
  rw [e]
  exact h

end DerivedGeometry

end
