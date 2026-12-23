import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.FatPoint
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Stable
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.DerivedGeometry.StableSheaves.PointGenerator
import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.Stable.FibreImage

/-!
# The unit generates the D-modules that come from the point

The unit is a compact generator of the D-modules on the point.  The pullback from the point to a
prestack keeps small colimits and fibres, so its values lie in every class of D-modules that is
closed under both and contains the unit.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.prop_app_of_isCompactGenerator`
* `ComplementaryLemmas.ContractiblePrestack.isCompactGenerator_dmod_point`
* `ComplementaryLemmas.ContractiblePrestack.prop_pullback_dmod`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- A class of objects that is closed under small colimits and fibres and contains the image of a
compact generator contains the image of every object. -/
theorem prop_app_of_isCompactGenerator {C D : SSet.{u}} (hC : IsStableCategory C)
    (hD : IsStableCategory D) {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    [∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n)] {x : C _⦋0⦌} (hx : IsCompactGenerator.{w} x)
    {Q : D _⦋0⦌ → Prop} (h₀ : Q (F.app _ x))
    (hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D)
      (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        (∀ v : K _⦋0⦌, Q (p.app _ v)) → Q (SSet.coconeApex c))
    (hfib : ∀ ⦃a b z y : D _⦋0⦌⦄ ⦃f'' : Edge a z⦄ ⦃g : Edge z y⦄ ⦃g'' : Edge a b⦄ ⦃f : Edge b y⦄
      ⦃h : Edge a y⦄ (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        SSet.IsZeroVertex D z → SSet.IsPullbackSquare τ₁ τ₂ → Q b → Q y → Q a)
    (y : C _⦋0⦌) : Q (F.app _ y) := by
  refine hx.2 (fun y => Q (F.app _ y)) h₀ (fun K hK p c hv hc => ?_)
    (fun a b z y f'' g g'' f h τ₁ τ₂ hz hsq hb hy => prop_app_of_isPullbackSquare hC hD hF Q
      (fun _ _ _ _ _ _ _ _ _ τ₁ τ₂ => hfib τ₁ τ₂) hz hsq hb hy) y
  obtain ⟨c', hc', -, hcol'⟩ := hF K hK p c hc
  exact hc' ▸ hcol K hK (p ≫ F) c' hcol' hv

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- **The unit is a compact generator of the D-modules on the point.** -/
theorem isCompactGenerator_dmod_point :
    IsCompactGenerator.{u} (structureSheaf (deRham (point k))) :=
  FurtherTheory.isCompactGenerator_of_isEquivalence (isEquivalence_toPoint_of_trivialFibrations
    (trivialFibrations_deRham _ trivialFibrations_point))
    (eqToIso (congrArg hoObj (underlyingPullback_structureSheaf _)))
    StableSheaves.isCompactGenerator_structureSheaf_point

variable {k}

/-- **The unit generates the D-modules that come from the point**: they lie in every class of
D-modules that contains the unit and is closed under small colimits and fibres. -/
theorem prop_pullback_dmod (S : Prestack k) {Q : (DMod S : SSet.{u + 1}) _⦋0⦌ → Prop}
    (h₀ : Q (structureSheaf (deRham S)))
    (hcol : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ DMod S)
      (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        (∀ v : K _⦋0⦌, Q (p.app _ v)) → Q (SSet.coconeApex c))
    (hfib : ∀ ⦃a b z y : (DMod S : SSet.{u + 1}) _⦋0⦌⦄ ⦃f'' : Edge a z⦄ ⦃g : Edge z y⦄
      ⦃g'' : Edge a b⦄ ⦃f : Edge b y⦄ ⦃h : Edge a y⦄ (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), SSet.IsZeroVertex (DMod S : SSet.{u + 1}) z →
        SSet.IsPullbackSquare τ₁ τ₂ → Q b → Q y → Q a)
    (V : (DMod (point k) : SSet.{u + 1}) _⦋0⦌) :
    Q ((underlyingPullback (deRhamMap (toPoint S))).app _ V) :=
  prop_app_of_isCompactGenerator (LinearSheaves.isStableCategory_qcoh _)
    (LinearSheaves.isStableCategory_qcoh _)
    (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback _)
    (isCompactGenerator_dmod_point k) (by rwa [underlyingPullback_structureSheaf]) hcol hfib V

end ComplementaryLemmas.ContractiblePrestack

end
