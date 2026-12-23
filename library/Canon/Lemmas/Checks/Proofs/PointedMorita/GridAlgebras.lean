import Canon.InfinityCat.CutPullback
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.DeltaExtension
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridFamilies
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization

/-!
# Algebras on open subsets give algebras over a shape

The objects over a shape `K` are the localization of the grids of boxes over `K` at the morphisms
that only enlarge the boxes.  So an algebra on the open subsets of `ℝⁿ` that inverts these morphisms
gives an algebra over `K` with the same values on all grids.

## Main results

* `FactorizationHomology.Grid.isLocalizationAt_toOver`
* `FactorizationHomology.Grid.exists_isDeltaAlg`
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat FurtherTheory FurtherNotions.GluedExcision

namespace FactorizationHomology.Grid

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- A morphism of grids *enlarges the boxes* if it is the identity of their object over `K`. -/
def Enlarges {g g' : Grid.{u} K a b} (f : g ⟶ g') : Prop :=
  ∃ h : g'.over = g.over, f.1 = eqToHom h

theorem enlarges_iff {g g' : Grid.{u} K a b} (f : g ⟶ g') :
    Enlarges f ↔ vertical (liftedOver.{u} a b) (ULiftHom.up.map f) := by
  have h (X Y : Over (DeltaN.of.{u} K)) (φ : Y ⟶ X) : (∃ h : Y = X, φ = eqToHom h) ↔
      ∃ h : ULiftHom.objUp.{u} (op X) = ULiftHom.objUp (op Y),
        ULiftHom.up.map φ.op = eqToHom h := by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨h, hφ⟩
      obtain rfl : X = Y := congrArg (fun X => (ULiftHom.objDown X).unop) h
      exact ⟨rfl, congrArg (fun φ => φ.down.unop) hφ⟩
  exact h _ _ f.1

/-- **The objects over `K` are the localization of the grids** at the morphisms that enlarge the
boxes. -/
theorem isLocalizationAt_toOver (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) : IsLocalizationAt
      (fun e : (nerve (Grid.{u} K a b)) _⦋1⦌ => Enlarges (ComposableArrows.hom e))
      (nerveMap (toOver (K := K) (a := a) (b := b))) := by
  have h := isLocalizationAt_nerveMap_of_chainLift (p := liftedOver.{u} a b)
    fun τ => isContractible_nerve_chainLift τ hab ha hb
  exact isLocalizationAt_iso_comp (T := nerveEdges (vertical (liftedOver.{u} a b)))
    (nerveLiftIso (Grid.{u} K a b)).symm (fun e => (enlarges_iff (ComposableArrows.hom e)).symm)
    (isLocalizationAt_comp_of_isEquivalence h (isEquivalence_of_isIso (nerveLiftIso _).hom))

variable {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- **Algebras over a shape from algebras on open subsets.** -/
theorem exists_isDeltaAlg (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) (hq : IsCoCartesianFibration q) (ht : IsCutPullback q p t)
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V} (hF : IsOperadMap (OpenFam.proj _) q F)
    (hv : ∀ ⦃g g' : Grid.{u} K a b⦄ (f : g ⟶ g'), Enlarges f →
      V.IsInvertibleEdge (F.app _ (ComposableArrows.mk₁ (toFam.map f)))) :
    ∃ M : NDelta.over.{u} K ⟶ C, IsDeltaAlg (NDelta.overProj K) p M ∧
      AreNaturallyEquivalentOver q (nerveMap (toOver (a := a) (b := b)) ≫ M ≫ t)
        (nerveMap toFam ≫ F) :=
  ComparisonTheorems.RelativeTensor.exists_isDeltaAlg_extension (isLocalizationAt_toOver hab ha hb) hq ht
    (by rw [Category.assoc, hF.1]; rfl) (fun e he => by
      obtain ⟨g, g', f, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (congrArg (fun d => V.IsInvertibleEdge (F.app _ d)) (nerveMap_app_mk₁ toFam f)).mpr
        (hv f he)) fun _ _ he => exists_isCoCartesianEdge_toFam hab ha hb hF he

end FactorizationHomology.Grid
