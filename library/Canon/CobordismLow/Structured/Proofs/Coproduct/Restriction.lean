import Canon.CobordismLow.Structured.Proofs.Local.Evaluation
import Canon.CobordismLow.Structured.Proofs.Semiadditive.Target
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Criterion for a disjoint union to map locally to a product

A family of diagrams with base points whose values at the point of `Γ` are weakly contractible
maps locally to a diagram when that diagram maps levelwise weakly equivalently to the product of
the family and the composites to the product are, up to homotopy of the maps that they induce,
the axes.

## Main results

* `CobordismLow.Coproduct.mk_precomp_eq_of_sections`: two sections of a levelwise weak equivalence
  induce homotopic maps.
* `CobordismLow.Coproduct.isLocal_sigmaDesc_of_axes`: the criterion.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HigherCat
open CartesianMonoidalCategory (toUnit)

namespace CobordismLow.Coproduct

open Local

variable {N : ℕ}

/-- Two sections of a levelwise weak equivalence induce homotopic maps of mapping spaces. -/
theorem mk_precomp_eq_of_sections {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N}
    (hC : IsTarget C) {X W : Diagram N} {r : W ⟶ X} {s s' : X ⟶ W}
    (hs : s ≫ r = 𝟙 X) (hs' : s' ≫ r = 𝟙 X) (hr : ∀ d, IsWeakEquivalence (r.app d)) :
    HomotopyClass.mk (Canon.mapSpace.precomp s (model C)) =
      HomotopyClass.mk (Canon.mapSpace.precomp s' (model C)) := by
  have := kanComplex_mapSpace_model hC X
  have := kanComplex_mapSpace_model hC W
  obtain ⟨g, -, hg⟩ := ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((isLocal_of_levelwise hr).isWeakEquivalence hC)).exists_homotopyInverse
  have key : ∀ t : X ⟶ W, t ≫ r = 𝟙 X →
      HomotopyClass.mk (Canon.mapSpace.precomp t (model C)) = HomotopyClass.mk g := fun t ht => by
    have h1 := HomotopyClass.mk_comp_congr_left hg (Canon.mapSpace.precomp t (model C))
    rw [Category.id_comp, Category.assoc, ← Canon.mapSpace.precomp_comp, ht,
      Canon.mapSpace.precomp_id, Category.comp_id] at h1
    exact h1.symm
  exact (key s hs).trans (key s' hs').symm

variable {ι : Type} {X : ι → Diagram N} [Fintype ι] [DecidableEq ι]

/-- The disjoint union of pointed diagrams, weakly contractible at the point of `Γ`, maps locally
to a diagram that is levelwise their product when, seen in the product, it is the union of the
axes up to homotopy of restriction maps. -/
theorem isLocal_sigmaDesc_of_axes {F : Diagram N} (b : ∀ t, (Functor.const _).obj (𝟙_ _) ⟶ X t)
    (h₀ : ∀ t k, IsWeakEquivalence (toUnit ((X t).obj (Semiadditive.origin, k))))
    (i : ∀ t, X t ⟶ F) (p : F ⟶ Semiadditive.prodDiagram X)
    (hp : ∀ d, IsWeakEquivalence (p.app d))
    (hi : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N), IsTarget C → ∀ t,
      HomotopyClass.mk (Canon.mapSpace.precomp (i t ≫ p) (model C)) =
        HomotopyClass.mk (Canon.mapSpace.precomp (Semiadditive.axisIncl X b t) (model C))) :
    IsLocal (sigmaDesc i) := isLocal_iff.2 fun C hC => by
  let G := model C
  let M := Canon.mapSpace (Semiadditive.prodDiagram X) G
  have hA : Canon.IsWeakEquivalence
      (Pi.lift fun t => Canon.mapSpace.precomp (Semiadditive.axisIncl X b t) G) :=
    Semiadditive.isWeakEquivalence_lift_precomp_axisIncl b (isInjectivelyFibrant_model hC)
      (Semiadditive.isSpecial_cobar (Semiadditive.isSpecial_uncurry hC.special))
      fun t k => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (h₀ t k)
  have hsplit : ∀ f : ∀ t, M ⟶ Canon.mapSpace (X t) G,
      Pi.lift f = Pi.lift (fun _ : ι => 𝟙 M) ≫ Limits.Pi.map f := fun f =>
    Pi.hom_ext _ _ fun t => by
      rw [Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc, Category.id_comp]
  have hB : Canon.IsWeakEquivalence
      (Pi.lift fun t => Canon.mapSpace.precomp (i t ≫ p) G) := by
    refine (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (((HigherCat.Bridge.isWeakEquivalence_iff _).1 hA).of_homotopyClass_eq ?_)
    rw [hsplit, hsplit]
    exact HomotopyClass.mk_comp_congr_right _
      (HomotopyClass.mk_pi_map_congr fun t => (hi C hC t).symm)
  have e : (Pi.lift fun t => Canon.mapSpace.precomp (i t ≫ p) G) =
      Canon.mapSpace.precomp p G ≫ Canon.mapSpace.precomp (sigmaDesc i) G ≫
        Pi.lift fun t => Canon.mapSpace.precomp (sigmaι (X := X) t) G :=
    Pi.hom_ext _ _ fun t => by
      rw [Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π, Canon.mapSpace.precomp_comp]
      refine congrArg (_ ≫ ·) ?_
      rw [← Canon.mapSpace.precomp_comp]
      exact congrArg (Canon.mapSpace.precomp · G) rfl
  rw [e, Canon.IsWeakEquivalence.comp_iff_right
    ((isLocal_of_levelwise hp).isWeakEquivalence hC)] at hB
  have := isIso_mapSpace_sigma X G
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 hB

end CobordismLow.Coproduct
