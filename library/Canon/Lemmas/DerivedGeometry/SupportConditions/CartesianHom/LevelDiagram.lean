/-
The admissible nerve of rings of the levels of a smooth point and its diagram of smooth dg points.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Admissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelScalars

/-!
# The level diagram of a smooth point of finite type

Over a field of characteristic zero, a smooth point of finite type has an admissible nerve of rings
and a diagram of smooth dg points on nonempty finite sets and injective maps, equivalent to the
diagram of its initial tuples, whose algebras have these rings as homology in degree zero.

## Main results

* `DerivedGeometry.Prestack.exists_levelDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial AreNaturallyEquivalent altSlice)

noncomputable section

namespace DerivedGeometry.Prestack

open tuplePower (Index InjectiveIndex SmallIndex injectiveMaps pointIndex pointIndexHom)

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {y₀ : Y.points _⦋0⦌}

/-- **The level diagram of a smooth point of finite type**: initial tuples `c`, their diagram `L`
with edges out of them, its lift `j` to smooth dg points, and the admissible nerve of rings `U`
with smooth arrows which is the homology in degree zero of the algebras of `j`, naturally in
injections. -/
theorem exists_levelDiagram (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hy : IsSmoothPoint Y y₀)
    (hfin : Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Y.proj y₀)) :
    ∃ (c : ∀ S : Index, ((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).obj
        (op S.1)) _⦋0⦌)
      (L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points)
      (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
      (U : FintypeCat.{0} ⥤ CommRingCat.{u}) (d : ℕ),
      (∀ S, IsStronglyInitial (c S)) ∧
      (∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
        ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _
          (c (AsSmall.down.obj S))) ∧
      (∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
        ∃ l : Edge (c (AsSmall.down.obj S))
            (((tuplePower (altSlice.forget (const y₀ : Δ[0] ⟶ Y.points))).map
              (AsSmall.down.map φ).hom.op).app _ (c (AsSmall.down.obj T))),
          L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
            ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ l.edge) ∧
      AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
        (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y) ∧
      SupportConditions.IsAdmissible U d ∧
      (U.map (FintypeCat.vertex (1 : FintypeCat.of (Fin 2)))).hom.Smooth ∧
      ∃ ρ : ∀ (S : FintypeCat.{0}) [Nonempty S], U.obj S ≃+*
          (algebraOf ((smoothPoints.algebra Y).app _
            (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S))))).1.zeroHomology,
        ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
          (hg : Function.Injective g)
          (φ : (algebraOf ((smoothPoints.algebra Y).app _
              (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex S))))).1 ⟶
            (algebraOf ((smoothPoints.algebra Y).app _
              (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex T))))).1),
          (algebraEdge φ).edge = (smoothPoints.algebra Y).app _
              (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
            ∀ r, ρ T (U.map g r) = CommDGAlgCat.zeroHomologyMap φ (ρ S r) := by
  choose c hc using exists_isStronglyInitial_tuple Y hy
  obtain ⟨d, hd⟩ := exists_isAdmissible_pointLevels hc hy hfin
  obtain ⟨L, j, hL, hl, hj, ⟨e⟩⟩ := exists_smoothLevels hc hT hy
  obtain ⟨ρ, hρ⟩ := exists_levelScalars (Y.pointLevels hc) (j ≫ smoothPoints.algebra Y) e
  exact ⟨c, L, j, _, d, hc, hL, hl, hj, hd, smooth_levelNerve hc hy, ρ, hρ⟩

end DerivedGeometry.Prestack
