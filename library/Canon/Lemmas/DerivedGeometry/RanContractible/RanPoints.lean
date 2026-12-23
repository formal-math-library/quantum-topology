import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.RanContractible.ConstantFamilies
import Canon.Lemmas.DerivedGeometry.RanContractible.ResolutionPiZero
import Canon.RingTheory.ReducedQuotient

/-!
# The points of the Ran space on resolutions

On the semifree resolutions of finitely generated algebras the points of the Ran space are the
non-empty finite subsets of the points in reduced quotients.  Hence their natural families are
constant, their derived limits vanish in positive degrees, and there is one in a nontrivial
algebra.

## Main definitions and results

* `DerivedGeometry.RanContractible.ranPoints`: the functor.
* `DerivedGeometry.RanContractible.ranPointsIso`: it is the finite subsets of reduced points.
* `DerivedGeometry.RanContractible.hasConstantFamilies_ranPoints`
* `DerivedGeometry.RanContractible.subsingleton_cohomology_ranPoints`
* `DerivedGeometry.RanContractible.exists_nontrivial_ranPoint`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

attribute [local instance 2000] Functor.hasLimits_moduleCat_succ

section Transport

variable {G G' : Algebras k ⥤ Type u}

/-- Constancy of natural families passes along isomorphisms of functors. -/
theorem hasConstantFamilies_of_iso (e : G ≅ G') (hG : HasConstantFamilies G) :
    HasConstantFamilies G' := by
  intro Φ hΦ W q hq
  obtain ⟨c, hc⟩ := hG Φ hΦ W (fun a => q ((CategoryOfElements.map e.hom).obj a))
    fun {a a'} f => hq ((CategoryOfElements.map e.hom).map f)
  refine ⟨c, fun ⟨A, x⟩ => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, e.hom.app A y = x :=
    ⟨e.inv.app A x, congr($(e.inv_hom_id_app A) x)⟩
  exact hc ⟨A, y⟩

/-- Vanishing of derived limits passes along isomorphisms of functors. -/
theorem subsingleton_cohomology_of_iso (e : G ≅ G') (W : ModuleCat.{u + 1} k) (n : ℕ)
    [Subsingleton (Cohomology G W n)] : Subsingleton (Cohomology G' W n) :=
  Function.Injective.subsingleton (f := fun x => pullback e.hom x) fun x y h => by
    have h' := congrArg (pullback e.inv) h
    rwa [← pullback_comp, ← pullback_comp, e.inv_hom_id, pullback_id, pullback_id] at h'

end Transport

variable [Algebra ℚ k] (X : Over (Spec (.of k)))

variable (k) in
/-- The reduced quotient of the components of the resolution. -/
abbrev resolutionReduced : Algebras k ⥤ CommAlgCat.{u} k :=
  resolution k ⋙ semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k

/-- The points of the Ran space on the resolutions of finitely generated algebras. -/
abbrev ranPoints : Algebras k ⥤ Type u :=
  resolutionReduced k ⋙ finiteSubsets (Prestack.algebraPoints X)

variable (k) in
/-- The reduced quotient of the components of the resolution is that of the algebra. -/
def resolutionReducedIso : resolutionReduced k ≅ reduction k :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (resolutionPiZeroIso k) (CommAlgCat.nilradicalReduction k) ≪≫
      NatIso.ofComponents (fun A => Iso.refl _) fun f => by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl

/-- The points of the Ran space on resolutions are the finite subsets of reduced points. -/
def ranPointsIso : ranPoints X ≅ finiteSubsets (reducedPoints X) :=
  Functor.isoWhiskerRight (resolutionReducedIso k) (finiteSubsets (Prestack.algebraPoints X)) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

variable [LocallyOfFiniteType X.hom] [GeometricallyConnected X.hom]

/-- The Ran space has a point on the resolution of a nontrivial algebra. -/
theorem exists_nontrivial_ranPoint : ∃ a : Points (ranPoints X), Nontrivial a.1.1 := by
  obtain ⟨a, ha⟩ := exists_nontrivial_finiteSubset X
  exact ⟨(CategoryOfElements.map (ranPointsIso X).inv).obj a, ha⟩

variable [CharZero k] [IsSeparated X.hom] [QuasiCompact X.hom]

/-- Natural families on the points of the Ran space on resolutions are constant. -/
theorem hasConstantFamilies_ranPoints : HasConstantFamilies (ranPoints X) :=
  hasConstantFamilies_of_iso (ranPointsIso X).symm (hasConstantFamilies_ran X)

/-- The derived limit of `A ⊗ W` over the points of the Ran space on resolutions vanishes in
positive degrees. -/
theorem subsingleton_cohomology_ranPoints (W : ModuleCat.{u + 1} k) (d : ℕ) :
    Subsingleton (Cohomology (ranPoints X) W (d + 1)) :=
  have := subsingleton_cohomology_ran X W d
  subsingleton_cohomology_of_iso (ranPointsIso X).symm W (d + 1)

end DerivedGeometry.RanContractible

end
