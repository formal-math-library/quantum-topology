import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.LocalExtensions
import Canon.Lemmas.LanglandsSpectral.SL.ConnectiveAlgebraInclusion

/-!
# Universal arrows to connective algebras

Let `e` be an arrow from a commutative dg algebra to a connective one through which all maps to
connective algebras factor uniquely.  Then the maps to trivial square-zero extensions `k ⊕ T` factor
uniquely through `e` too, if the homology of `T` is bounded below.

## Main results

* `ComplementaryLemmas.CoaffineStack.exists_connective_toAlgebras`: the extensions by connective complexes
  are connective.
* `ComplementaryLemmas.CoaffineStack.isLocalObject_of_isUniversalArrow`: the extensions by complexes with
  homology bounded below are local.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry LanglandsSpectral

namespace ComplementaryLemmas.CoaffineStack

variable {k : Type u} [Field k]

/-- The extension of a complex has the homology of the complex in degrees other than zero. -/
theorem homologyVanishes_extension {T : SemifreeModule (groundAlgebra k).obj} {i : ℤ} (hi : i ≠ 0)
    (hT : T.toDGModule.HomologyVanishes i) : (extension T).toDGModule.HomologyVanishes i := by
  intro x hx
  have h := DGModule.map_mem_boundaries (inclusionMap T)
    (hT (DGModule.map_mem_cycles (projectionMap T) hx))
  have hxT : (inclusionMap T).toLinearMap ((projectionMap T).toLinearMap x) = x := by
    refine (ofRing_toRing _).symm.trans (Eq.trans (congrArg (ofRing T) ?_) (ofRing_toRing x))
    refine (toRing_inclusionMap _).trans (TrivSqZeroExt.ext ?_ rfl)
    exact (fst_toRing_eq_zero (z := ⟨i, x, hx.1⟩) hi).symm
  rwa [hxT] at h

/-- The complex underlying the algebra `k ⊕ T`. -/
theorem toAlgebras_app_forget [Algebra ℚ k] (T : SemifreeModuleCat (groundAlgebra k).obj) :
    (commutativeAlgebraForget (vectProj k)).app _
        ((toAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm T)) =
      (SatakeTheory.semifreeModule (groundSemifree k)).app (op ⦋0⦌)
        (nerveEquiv.symm ((extensionFunctor k).obj T)) :=
  (comp_app_of_comp_eq toAlgebras_forget (op ⦋0⦌) (nerveEquiv.symm T)).trans
    (congrArg ((SatakeTheory.semifreeModule (groundSemifree k)).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))

variable [CharZero k]

/-- The extension of a connective complex is a connective algebra. -/
theorem exists_connective_toAlgebras [Algebra ℚ k] (T : SemifreeModuleCat (groundAlgebra k).obj)
    (hT : ∀ i < 0, (SemifreeModule.toDGModule T).HomologyVanishes i) :
    ∃ B, (connectiveAlgebrasMap k).app (op ⦋0⦌) B =
      (toAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm T) := by
  obtain ⟨g, hg⟩ := exists_lift_connectiveAlgebras k
    (SSet.const ((toAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm T)) : Δ[0] ⟶ _) fun v => by
      rw [SSet.const_app]
      refine (congrArg (fun x => x.1 ∈ connectiveTuples k) (toAlgebras_app_forget T)).mpr ?_
      exact fun a i hi => homologyVanishes_extension hi.ne (hT i hi)
  exact ⟨g.app _ (stdSimplex.obj₀Equiv.symm 0),
    (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) _).trans
      (SSet.const_app_vertex _ _)⟩

/-- The complexes underlying connective algebras are connective. -/
theorem forget_mem_connectiveTuples
    (B : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :
    ((commutativeAlgebraForget (vectProj k)).app _ ((connectiveAlgebrasMap k).app _ B)).1 ∈
      connectiveTuples k := by
  have h := congrArg Subtype.val
    (algebrasMap_forget_app (isSymmetricMonoidalFunctor_connectiveVect_ι k) B)
  have h' := ((commutativeAlgebraForget (connectiveVectProj k)).app _ B).1.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h'
  exact (congrArg (· ∈ connectiveTuples k) h).mpr h'

variable {a : (commutativeAlgebras (vectProj k) : SSet.{u + 1}) _⦋0⦌}
  {b : (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌}
  {e : Edge a ((connectiveAlgebrasMap k).app _ b)}

/-- **Extensions by complexes with homology bounded below are local** for a universal arrow to the
connective algebras. -/
theorem isLocalObject_of_isUniversalArrow [Algebra ℚ k]
    (he : IsUniversalArrow (connectiveAlgebrasMap k) e)
    {T : SemifreeModuleCat (groundAlgebra k).obj} {n : ℕ}
    (hT : ∀ i < -(n : ℤ), (SemifreeModule.toDGModule T).HomologyVanishes i) :
    IsLocalObject {e.edge} ((toAlgebras k).app (op ⦋0⦌) (nerveEquiv.symm T)) := by
  have := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (vectProj k)) := quasicategory_commutativeAlgebras
  have := (isSymmetricMonoidal_connectiveVectProj k).isCoCartesianFibration.1
  have : Quasicategory (commutativeAlgebras (connectiveVectProj k)) :=
    quasicategory_commutativeAlgebras
  have hb : ∀ B, IsLocalObject {e.edge} ((connectiveAlgebrasMap k).app _ B) := fun B => by
    obtain ⟨φ, hφ, h⟩ := he B
    exact isLocalObject_singleton_iff.2
      ((isHomotopyEquivalence_iff_isOrth (isFullInclusion_connectiveAlgebrasMap k) hφ).1 h)
  refine isLocalObject_toAlgebras (hb b) (fun T hT => ?_) n T hT
  obtain ⟨B, hB⟩ := exists_connective_toAlgebras T hT
  exact hB ▸ hb B

end ComplementaryLemmas.CoaffineStack
