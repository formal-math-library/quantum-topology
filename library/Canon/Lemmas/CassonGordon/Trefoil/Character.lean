/-
The character and the degree of the torus bundle.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.Bordism.CoverValues
import Canon.Lemmas.CassonGordon.Signature.QuotientCochains
import Canon.Lemmas.CassonGordon.Trefoil.FlatQuotients
import Canon.Lemmas.CGP.Keychain.GluingClass
import Canon.Lemmas.Knot.CharacterPair

/-!
# The character and the degree of the torus bundle

The labels of the cover of the bundle by the 3-torus give the character, the first component, and
three times the time gives the degree.

## Main definitions

* `Knot.CassonGordon.Hex.bundleProjection`, `Knot.CassonGordon.Hex.bundleLabel`,
  `Knot.CassonGordon.Hex.bundlePhase`.
* `Knot.CassonGordon.Hex.bundleCharacter`, `Knot.CassonGordon.Hex.bundleDegree`.

## Main results

* `Knot.CassonGordon.Hex.bundleCharacter_circleSimplex`,
  `Knot.CassonGordon.Hex.bundleDegree_circleSimplex`: the values on loops from a lift.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
open Knot.IsZeroSurgeryOfLift SingularHomology
open scoped Real
open Manifold (FlatTorus)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The projection onto the bundle as a continuous map. -/
def bundleProjection : C(FlatTorus 3, Bundle) := ⟨toBundle, contMDiff_toBundle.continuous⟩

theorem isQuotientCoveringMap_bundleProjection :
    IsQuotientCoveringMap bundleProjection (Multiplicative Deck) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem exists_bundleLabel : ∃ (c : singularCochain Bundle Deck 1) (b : FlatTorus 3 → Deck),
    IsCocycleCover c bundleProjection b ∧
      ∀ (g : Multiplicative Deck) q, b (g • q) = g.toAdd + b q :=
  _root_.CassonGordon.exists_isCocycleCover_quotient isQuotientCoveringMap_bundleProjection

/-- The cochain of the labels of the cover. -/
def bundleCochain : singularCochain Bundle Deck 1 := Classical.choose exists_bundleLabel

/-- The labels of the cover. -/
def bundleLabel : FlatTorus 3 → Deck := Classical.choose (Classical.choose_spec exists_bundleLabel)

theorem isCocycleCover_bundleLabel :
    IsCocycleCover bundleCochain bundleProjection bundleLabel :=
  (Classical.choose_spec (Classical.choose_spec exists_bundleLabel)).1

theorem bundleLabel_smul (g : Multiplicative Deck) (q : FlatTorus 3) :
    bundleLabel (g • q) = g.toAdd + bundleLabel q :=
  (Classical.choose_spec (Classical.choose_spec exists_bundleLabel)).2 g q

/-- **Three times the time, on the circle.** -/
def bundlePhase : C(Bundle, Circle) where
  toFun := Quotient.lift (fun q : FlatTorus 3 => AddCircle.toCircle (3 • q 2)) fun q q'
      ⟨g, hg⟩ => by
    show AddCircle.toCircle (3 • q 2) = AddCircle.toCircle (3 • q' 2)
    have h : q 2 = q' 2 + (((g.toAdd.2.val : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← hg]; rfl
    rw [h, nsmul_add, ← AddCircle.coe_nsmul]
    refine congrArg AddCircle.toCircle (add_eq_left.2 ?_)
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨g.toAdd.2.val, by simp [-ZMod.natCast_val]; ring⟩
  continuous_toFun := Continuous.quotient_lift (show Continuous
      fun q : FlatTorus 3 => AddCircle.toCircle (3 • q 2) from AddCircle.continuous_toCircle.comp
        (show Continuous fun q : FlatTorus 3 => 3 • q 2 from (continuous_apply 2).nsmul 3)) _

theorem bundlePhase_toBundle (q : FlatTorus 3) :
    bundlePhase (toBundle q) = AddCircle.toCircle (3 • q 2) := rfl

theorem exists_bundleCharacter : ∃ ψ : integralH1 Bundle →+ ZMod 3,
    ∀ c : singularChain Bundle 1, singularChainBoundary Bundle 1 c = 0 →
      ψ (chainClass c) = Finsupp.linearCombination ℤ (fun σ => (bundleCochain σ).1) c :=
  exists_hom_chainClass (φ := fun σ => (bundleCochain σ).1)
    (mem_singularCocycles_of_increase (b := fun q => (bundleLabel q).1)
      isQuotientCoveringMap_bundleProjection fun e => by
        rw [← Prod.fst_sub, ← isCocycleCover_bundleLabel.edge e, add_sub_cancel_left])

/-- **The character of the bundle.** -/
def bundleCharacter : integralH1 Bundle →+ ZMod 3 := Classical.choose exists_bundleCharacter

theorem bundleCharacter_chainClass {c : singularChain Bundle 1}
    (hc : singularChainBoundary Bundle 1 c = 0) :
    bundleCharacter (chainClass c) =
      Finsupp.linearCombination ℤ (fun σ => (bundleCochain σ).1) c :=
  Classical.choose_spec exists_bundleCharacter c hc

theorem circleCochain_mem (e : ℤ) : circleCochain ℤ e ∈ singularCocyclesB ℤ Circle ℤ 1 := by
  rw [singularCocycles_one_eq]
  exact circleCochain_mem_oneCocycles ℤ e

theorem exists_bundleDegree : ∃ ψ : integralH1 Bundle →+ ℤ,
    ∀ c : singularChain Bundle 1, singularChainBoundary Bundle 1 c = 0 →
      ψ (chainClass c) = Finsupp.linearCombination ℤ
        (fun σ => circleCochain ℤ (1 : ℤ) (singularSimplexMap 1 bundlePhase σ)) c :=
  exists_hom_chainClass (φ := fun σ => circleCochain ℤ (1 : ℤ) (singularSimplexMap 1 bundlePhase σ))
    (singularCocycleMap ℤ ℤ 1 bundlePhase ⟨_, circleCochain_mem 1⟩).2

/-- **The degree of the bundle.** -/
def bundleDegree : integralH1 Bundle →+ ℤ := Classical.choose exists_bundleDegree

theorem bundleDegree_chainClass {c : singularChain Bundle 1}
    (hc : singularChainBoundary Bundle 1 c = 0) :
    bundleDegree (chainClass c) = Finsupp.linearCombination ℤ
      (fun σ => circleCochain ℤ (1 : ℤ) (singularSimplexMap 1 bundlePhase σ)) c :=
  Classical.choose_spec exists_bundleDegree c hc

variable {γ : C(Circle, Bundle)} {Γ : C(unitInterval, FlatTorus 3)}

/-- A lift of a loop lifts its simplex. -/
theorem singularSimplexMap_ofPath_lift (hΓ : ∀ t, toBundle (Γ t) = γ (Circle.exp (2 * π * t))) :
    singularSimplexMap 1 bundleProjection
      (ofPath (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1))) = circleSimplex γ :=
  ext_toMap fun s => by
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
    exact hΓ _

/-- **The character on a loop**: the first component of the element that moves the start of a
lift to its end. -/
theorem bundleCharacter_circleSimplex (hΓ : ∀ t, toBundle (Γ t) = γ (Circle.exp (2 * π * t)))
    {g : Deck} (hg : Γ 1 = deck₃ g (Γ 0)) :
    bundleCharacter (chainClass (Finsupp.single (circleSimplex γ) 1)) = g.1 := by
  rw [bundleCharacter_chainClass (singularChainBoundary_circleSimplex γ),
    Finsupp.linearCombination_single, one_smul]
  have h := isCocycleCover_bundleLabel.edge (ofPath (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)))
  rw [singularSimplexMap_ofPath_lift hΓ, toMap_ofPath_vertex_zero, toMap_ofPath_vertex_one, hg,
    show deck₃ g (Γ 0) = Multiplicative.ofAdd g • Γ 0 from rfl, bundleLabel_smul, toAdd_ofAdd,
    add_comm g] at h
  exact congrArg Prod.fst (add_left_cancel h)

/-- **The degree on a loop**: three times the rise of the time along a lift. -/
theorem bundleDegree_circleSimplex (hΓ : ∀ t, toBundle (Γ t) = γ (Circle.exp (2 * π * t)))
    (θ : C(unitInterval, ℝ)) (hθ : ∀ t, Γ t 2 = ((θ t : ℝ) : AddCircle (1 : ℝ))) {w : ℤ}
    (hw : θ 1 - θ 0 = (w : ℝ) / 3) :
    bundleDegree (chainClass (Finsupp.single (circleSimplex γ) 1)) = w := by
  rw [bundleDegree_chainClass (singularChainBoundary_circleSimplex γ),
    Finsupp.linearCombination_single, one_smul]
  let δ : Path (bundlePhase (toBundle (Γ 0))) (bundlePhase (toBundle (Γ 1))) :=
    (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)).map (bundlePhase.comp bundleProjection).continuous
  have hs : singularSimplexMap 1 bundlePhase (circleSimplex γ) = ofPath δ := by
    rw [← singularSimplexMap_ofPath_lift hΓ]
    exact ext_toMap fun s => by
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
      rfl
  have hend : bundlePhase (toBundle (Γ 0)) = bundlePhase (toBundle (Γ 1)) := by
    rw [hΓ, hΓ]
    simp
  rw [hs]
  refine (circleCochain_ofPath_eq_of_lift (1 : ℤ) δ hend
    ⟨fun t => 2 * π * (3 * θ t), continuous_const.mul (continuous_const.mul θ.continuous)⟩
    (fun t => ?_) w ?_).trans (by simp)
  · show Circle.exp (2 * π * (3 * θ t)) = bundlePhase (toBundle (Γ t))
    rw [bundlePhase_toBundle, hθ, ← AddCircle.coe_nsmul, AddCircle.toCircle_apply_mk]
    refine congrArg Circle.exp ?_
    simp
  · show 2 * π * (3 * θ 1) = 2 * π * (3 * θ 0) + (w : ℝ) * (2 * π)
    rw [show θ 1 = θ 0 + (w : ℝ) / 3 by linarith]
    ring

end Knot.CassonGordon.Hex

end
