import Canon.InfinityCat.CutPullback
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.DeltaExtension
import Canon.Lemmas.Checks.PointedMorita.FlagGridChains
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagGridInert
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization

/-!
# Algebras on open subsets give algebras over the globular morphisms to a shape

The globular morphisms to a shape `K` are the localization of the flag grids over `K` at the
morphisms that only enlarge the boxes.  So an algebra on the open subsets of `ℝⁿ` that inverts these
morphisms gives an algebra over the globular morphisms with the same values on all flag grids.

## Main results

* `FactorizationHomology.FlagGrid.isLocalizationAt_toBase`
* `FactorizationHomology.FlagGrid.exists_isDeltaAlg`
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat FurtherTheory FurtherNotions.GluedExcision

namespace FactorizationHomology.FlagGrid

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}

/-- A morphism of flag grids *enlarges the boxes* if it is the identity of their shape. -/
def Enlarges {g g' : FlagGrid.{u} K a b} (f : g ⟶ g') : Prop :=
  ∃ h : g.base = g'.base, f.1 = eqToHom h

theorem enlarges_iff {g g' : FlagGrid.{u} K a b} (f : g ⟶ g') :
    Enlarges f ↔ vertical (liftedBase.{u} a b) (ULiftHom.up.map f) := by
  have h (X Y : Globular.{u} K) (φ : X ⟶ Y) : (∃ h : X = Y, φ = eqToHom h) ↔
      ∃ h : ULiftHom.objUp.{u} X = ULiftHom.objUp Y, ULiftHom.up.map φ = eqToHom h := by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨h, hφ⟩
      obtain rfl : X = Y := congrArg ULiftHom.objDown h
      exact ⟨rfl, congrArg ULift.down hφ⟩
  exact h _ _ f.1

/-- **The globular morphisms to `K` are the localization of the flag grids** at the morphisms that
enlarge the boxes. -/
theorem isLocalizationAt_toBase (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) : IsLocalizationAt
      (fun e : (nerve (FlagGrid.{u} K a b)) _⦋1⦌ => Enlarges (ComposableArrows.hom e))
      (nerveMap (toBase (K := K) (a := a) (b := b))) := by
  have h := isLocalizationAt_nerveMap_of_chainLift (p := liftedBase.{u} a b)
    fun τ => isContractible_nerve_chainLift hab ha hb τ
  exact isLocalizationAt_iso_comp (T := nerveEdges (vertical (liftedBase.{u} a b)))
    (nerveLiftIso (FlagGrid.{u} K a b)).symm
    (fun e => (enlarges_iff (ComposableArrows.hom e)).symm)
    (isLocalizationAt_comp_of_isEquivalence h (isEquivalence_of_isIso (nerveLiftIso _).hom))

/-- There is a flag grid over every globular morphism to `K`. -/
theorem exists_base_eq (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) (X : Globular.{u} K) : ∃ g : FlagGrid.{u} K a b, g.base = X := by
  obtain ⟨⟨c, hc⟩⟩ := (isContractible_nerve_chainLift hab ha hb
    (ComposableArrows.mk₀ (ULiftHom.objUp X))).1
  exact ⟨ULiftHom.objDown (c.obj 0), congrArg ULiftHom.objDown (Functor.congr_obj hc 0)⟩

variable {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n} {t : C ⟶ V}

/-- **Algebras over the globular morphisms to a shape from algebras on open subsets.** -/
theorem exists_isDeltaAlg (hab : ∀ d k, a d k < b d k) (ha : ∀ d, Monotone (a d))
    (hb : ∀ d, Monotone (b d)) (hq : IsCoCartesianFibration q) (ht : IsCutPullback q p t)
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V} (hF : IsOperadMap (OpenFam.proj _) q F)
    (hv : ∀ ⦃g g' : FlagGrid.{u} K a b⦄ (f : g ⟶ g'), Enlarges f →
      V.IsInvertibleEdge (F.app _ (ComposableArrows.mk₁ (toFam.map f)))) :
    ∃ M : nerve (Globular.{u} K) ⟶ C,
      IsDeltaAlg (nerveMap (CategoryOfElements.π (globularMaps.{u} K))) p M ∧
        AreNaturallyEquivalentOver q (nerveMap (toBase (a := a) (b := b)) ≫ M ≫ t)
          (nerveMap toFam ≫ F) :=
  ComparisonTheorems.RelativeTensor.exists_isDeltaAlg_extension (isLocalizationAt_toBase hab ha hb) hq ht
    (by rw [Category.assoc, hF.1]; rfl) (fun e he => by
      obtain ⟨g, g', f, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (congrArg (fun d => V.IsInvertibleEdge (F.app _ d)) (nerveMap_app_mk₁ toFam f)).mpr
        (hv f he)) fun _ _ he => exists_isCoCartesianEdge_toFam (exists_base_eq hab ha hb) hF he

end FactorizationHomology.FlagGrid
