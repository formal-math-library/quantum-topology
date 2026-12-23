import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.OrdinaryAlgebras
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.LanglandsSpectral.ICN.LiftShape
import Mathlib.RingTheory.FinitePresentation

/-!
# Points of the spectrum of the zero ring

The zero ring maps to no other ring.  So for a cocone of nonzero algebras with the zero ring at its
end, the spectrum of the zero ring has a point over the cocone and none over its start.

## Main results

* `DerivedGeometry.finitePresentation_zeroAlgebra`: the zero ring is of finite presentation.
* `DerivedGeometry.exists_cocone_zeroAlgebra`: the cocone, among animated algebras without higher
  homotopy groups.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open Limits DerivedGeometry.animatedAlgebras

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

variable (k) in
/-- The zero ring as an animated algebra. -/
abbrev zeroAlgebra : (animatedAlgebras k) _⦋0⦌ :=
  ofAlgebra (k := k) PUnit.{u + 1}

/-- The zero ring is of finite presentation. -/
theorem finitePresentation_zeroAlgebra :
    Algebra.FinitePresentation k ((piZeroChain (zeroAlgebra k)).obj (0 : Fin 1)) := by
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) PUnit.{u + 1}
  have : Algebra.FinitePresentation k PUnit.{u + 1} :=
    Algebra.FinitePresentation.of_surjective (f := Algebra.ofId k PUnit.{u + 1})
      (fun _ => ⟨0, rfl⟩) ⟨{1}, by
        rw [Finset.coe_singleton, Ideal.span_singleton_one]
        exact ((Ideal.eq_top_iff_one _).2 rfl).symm⟩
  exact Algebra.FinitePresentation.equiv (CommAlgCat.algEquivOfIso i).symm

/-- The zero ring maps to no other ring. -/
theorem isEmpty_edge_zeroAlgebra (B : Type u) [CommRing B] [Algebra k B] [Nontrivial B] :
    IsEmpty (SSet.Edge (zeroAlgebra k) (ofAlgebra (k := k) B)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨h₀, h₁⟩ := DiscreteValues.app_endpoints (piZero k) e
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) PUnit.{u + 1}
  obtain ⟨j⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) B
  let a := CommAlgCat.algEquivOfIso (eqToIso h₀.symm ≪≫ i)
  let b := CommAlgCat.algEquivOfIso (eqToIso h₁.symm ≪≫ j)
  let f : PUnit.{u + 1} →+* B :=
    (b.toRingEquiv.toRingHom.comp (piZeroMap e.edge)).comp a.symm.toRingEquiv.toRingHom
  exact not_subsingleton B f.codomain_trivial

/-- **A cocone of nonzero algebras that ends at the zero ring**, among animated algebras without
higher homotopy groups: the spectrum of the zero ring has points over it and none over its start. -/
theorem exists_cocone_zeroAlgebra {J : Type u} [SmallCategory J] [Nonempty J]
    {G : ULift.{u + 1} J ⥤ CommAlgCat.{u} k} (hG : ∀ j, Nontrivial (G.obj j)) (d : Cocone G)
    (hd : d.pt = CommAlgCat.of k PUnit.{u + 1}) :
    let T := InfinityCat.fullSubcomplex (animatedAlgebras k)
      {A | ∀ m, 0 < m → Subsingleton (homotopyGroup m A (0 : Fin 1))}
    ∃ (h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (T : SSet.{u + 1})) (x : (T : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ h = SSet.const x ∧ (Nonempty (IsColimit d) → InfinityCat.IsColimitCocone h x) ∧
      IsEmpty ((fibreProduct (Prestack.Spec (zeroAlgebra k)).proj (ι₀ ≫ h ≫ T.ι) :
        SSet.{u + 1}) _⦋0⦌) ∧
      Nonempty ((fibreProduct (Prestack.Spec (zeroAlgebra k)).proj (h ≫ T.ι) :
        SSet.{u + 1}) _⦋0⦌) := by
  intro T
  have := animatedAlgebras.quasicategory k
  obtain ⟨E, hE, hE'⟩ := exists_isEquivalence_vanishing k
  let χ := LanglandsSpectral.liftShape J
  let h₀ : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
    χ.inv ▷ Δ[1] ≫ nerveCocone d
  have hT : (h₀ ≫ E) ≫ T.ι = h₀ ≫ ofAlgebraFunctor k := by rw [Category.assoc, hE']
  have hstart : ∀ v, (ι₀ ≫ (h₀ ≫ E) ≫ T.ι).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj v)) =
      ofAlgebra (k := k) (G.obj ⟨v⟩) := fun v => by
    have e : ι₀ ≫ h₀ = χ.inv ≫ nerveMap G := by rw [ι₀_comp_assoc, ι₀_nerveCocone]
    rw [hT, ← Category.assoc, e]
    refine Eq.trans ?_ (DiscreteValues.discreteSimplex_mk₀ (G.obj ⟨v⟩))
    exact congrArg ((ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hend : ∀ v, ((h₀ ≫ E) ≫ T.ι).app (op ⦋0⦌) ((ι₁ : _ ⟶ _ ⊗ Δ[1]).app _ v) =
      zeroAlgebra k := fun v => by
    rw [hT]
    refine Eq.trans ?_ (DiscreteValues.discreteSimplex_mk₀ PUnit.{u + 1})
    exact congrArg ((ofAlgebraFunctor k).app (op ⦋0⦌)) ((ComposableArrows.ext₀ rfl :
      h₀.app (op ⦋0⦌) ((ι₁ : _ ⟶ _ ⊗ Δ[1]).app _ v) = ComposableArrows.mk₀ d.pt).trans
        (congrArg ComposableArrows.mk₀ hd))
  refine ⟨h₀ ≫ E, E.app _ (nerveEquiv.symm d.pt), ?_, fun hc => ?_, ⟨fun p => ?_⟩, ?_⟩
  · refine ι₁_comp_comp_eq_const E ?_
    exact (ι₁_comp_assoc _ _).trans ((congrArg (χ.inv ≫ ·) (ι₁_nerveCocone d)).trans
      (SSet.comp_const _ _))
  · have hc := ((isColimitCocone_nerveCocone_iff d).2 hc).iso_comp χ.symm
    exact (hE.isColimitCocone_comp_iff hc.1).2 hc
  · obtain ⟨⟨y, v⟩, hp⟩ := p
    obtain ⟨⟨v⟩, rfl⟩ := nerveEquiv.symm.surjective v
    have hi : IsStronglyInitial (Prestack.Spec.identityPoint (zeroAlgebra k)) :=
      HomInitial.isStronglyInitial_identity _
    obtain ⟨e⟩ := hi.nonempty_edge y
    have := hG ⟨v⟩
    exact (isEmpty_edge_zeroAlgebra (k := k) (G.obj ⟨v⟩)).false
      ((e.map (Prestack.Spec (zeroAlgebra k)).proj).ofEq (Prestack.Spec.proj_identityPoint _)
        ((show _ = _ from hp).trans (hstart v)))
  · let v : (nerve (AsSmall.{u + 1} J) : SSet.{u + 1}) _⦋0⦌ :=
      nerveEquiv.symm (AsSmall.up.obj (Classical.arbitrary J))
    exact ⟨(Prestack.Spec.identityPoint _, (ι₁ : _ ⟶ _ ⊗ Δ[1]).app _ v),
      (Prestack.Spec.proj_identityPoint _).trans (hend v).symm⟩

end DerivedGeometry

end
