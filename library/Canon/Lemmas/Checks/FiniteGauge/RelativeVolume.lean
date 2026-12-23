/-
The volume of the groupoid of the bundles with a given boundary value counts the extensions of the
holonomy.
-/
import Canon.FiniteGauge.Holonomy
import Canon.Lemmas.Checks.FiniteGauge.ClassifyingIntegral
import Canon.Lemmas.FiniteGauge.InvariantLink
import Canon.Lemmas.FiniteGauge.RelativeHolonomyCount

/-!
# The volume of the bundles with a given boundary value

In the untwisted theory of Freed and Quinn the path integral over a manifold `X` with boundary, at a
bundle `Q` over the boundary, is the volume of the groupoid of the bundles over `X` with an
identification of the restriction with `Q`: the sum over its classes of the inverse of the order of
the group of automorphisms.  For connected `X` and a connected, non-empty boundary the volume is the
number of the homomorphisms of the fundamental group of `X` that extend the holonomy of `Q`.

## Main results

* `Checks.GaugeTheory.finsum_relativeBundle_eq_card_extensions`: the volume of
  `FiniteGauge.RelativeBundle`.
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB

universe v

namespace Checks.GaugeTheory

variable {Γ : Type v} [Group Γ] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The volume of the bundles with a given boundary value.**  Let `ι : Y → X` be an injective
continuous map of path-connected spaces with the local properties of manifolds, `Q` a principal
bundle over `Y` and `e` a point of `Q` over `y₀`.  The sum over the classes of the bundles over `X`
with an identification of their restriction with `Q`, of the inverse of the order of the group of
automorphisms, is the number of the homomorphisms from the fundamental group of `X` at `ι y₀` to the
structure group whose composite with the map that `ι` induces is the holonomy of `Q` at `e`. -/
theorem finsum_relativeBundle_eq_card_extensions [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) [PathConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {ι : C(Y, X)} (hι : Function.Injective ι)
    (Q : PrincipalBundleB Γ Y) {y₀ : Y} (e : Q.proj ⁻¹' {y₀}) :
    ∑ᶠ c : Quotient (isIsomorphicSetoid (RelativeBundle ι Q)), (Nat.card (Aut c.out) : ℂ)⁻¹ =
      Nat.card {γ : FundamentalGroup X (ι y₀) →* Γ //
        γ.comp (FundamentalGroup.map ι y₀) = Q.holonomy e} := by
  classical
  let S : ∀ y, Q.proj ⁻¹' {y} := Function.update (fun y => (Q.nonempty_fiber y).some) y₀ e
  have hS : S y₀ = e := Function.update_self ..
  have h := finsum_relativeBundle_eq_bundleIntegral hX hι Q S (fun _ => (1 : ℂ))
    (fun _ _ _ _ => rfl) (fun _ _ => 1) fun _ _ _ _ => rfl
  simp only [mul_one] at h
  rw [h, bundleIntegral_one_eq_card_extensions ι hι y₀ (Q.toPathTransport S)]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_))
  have key : ∀ p : Path y₀ y₀,
      Q.holonomy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        ((Q.toPathTransport S).toFun p)⁻¹ := fun p => by
    rw [← hS]
    exact Q.holonomy_fromPath S p
  refine ⟨fun h => MonoidHom.ext fun c => ?_, fun h p => ?_⟩
  · induction c using Quotient.inductionOn with
    | _ p => exact (h p).trans (key p).symm
  · exact (DFunLike.congr_fun h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).trans
      (key p)

end Checks.GaugeTheory
