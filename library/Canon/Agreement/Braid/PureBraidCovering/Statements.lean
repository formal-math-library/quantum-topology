import Canon.Agreement.Braid.OrbitProjection
import Canon.Braid.PlaneConfiguration
import Mathlib.Topology.Covering.Basic

/-!
# The covering of the unordered by the ordered configurations of the plane

The ordered configurations of the plane are a connected covering of the unordered ones with deck
group the symmetric group, and this gives the exact sequence of the pure braid group, the braid
group and the symmetric group.
-/

open Function

namespace RefAgreement.Braid

/-- **The pure braid covering** (Fox–Neuwirth). For `n ≥ 1` let `π` be the orbit projection of the
configurations of `n` points of `ℂ`, based at `(1, …, n)`, and let `g` act by sending `x` to
`x ∘ g⁻¹`. The groups are Mathlib's fundamental groups, in which the right factor of a product is
traversed first; `σ_{j+1}` is the class of the counterclockwise half twist.

1. `π` is a covering map with connected total space.
2. It is invariant under the permutations, they are transitive on each fibre, and each
homeomorphism over the base is the action of exactly one of them.
3. Each fibre has `n!` points.
4. The induced map of fundamental groups is injective with image of index `n!`.
5. A surjective homomorphism `φ` onto the permutations sends each `σ_{j+1}` to the transposition
of `j` and `j + 1`, has that image as kernel, and a path from the base point over a loop of
class `b` ends at `φ(b)⁻¹ · (1, …, n) = (φ(b)(1), …, φ(b)(n))`.

Catalogue: qt-thm-w-ref-add-purebraidcovering -/
theorem pureBraidCovering (n : ℕ) (hn : 1 ≤ n) :
    (IsCoveringMap (orbitProjection (Fin n) ℂ) ∧
      ConnectedSpace (TopCat.configurationSpace (Fin n) ℂ)) ∧
    ((∀ (g : Equiv.Perm (Fin n)) (x : TopCat.configurationSpace (Fin n) ℂ),
        orbitProjection (Fin n) ℂ ⟨x.1 ∘ ⇑g⁻¹, x.2.comp g⁻¹.injective⟩ =
          orbitProjection (Fin n) ℂ x) ∧
      (∀ x y : TopCat.configurationSpace (Fin n) ℂ,
        orbitProjection (Fin n) ℂ x = orbitProjection (Fin n) ℂ y →
          ∃ g : Equiv.Perm (Fin n), y.1 = x.1 ∘ ⇑g⁻¹) ∧
      ∀ h : TopCat.configurationSpace (Fin n) ℂ ≃ₜ TopCat.configurationSpace (Fin n) ℂ,
        (∀ x, orbitProjection (Fin n) ℂ (h x) = orbitProjection (Fin n) ℂ x) →
          ∃! g : Equiv.Perm (Fin n), ∀ x, (h x).1 = x.1 ∘ ⇑g⁻¹) ∧
    (∀ y : UnorderedConfigurationSpace (Fin n) ℂ,
      Nat.card (orbitProjection (Fin n) ℂ ⁻¹' {y}) = n.factorial) ∧
    (Injective (FundamentalGroup.map (orbitProjection (Fin n) ℂ) (_root_.Braid.orderedBase n)) ∧
      (FundamentalGroup.map (orbitProjection (Fin n) ℂ) (_root_.Braid.orderedBase n)).range.index =
        n.factorial) ∧
    ∃ φ : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (_root_.Braid.planeBase n) →*
        Equiv.Perm (Fin n),
      Surjective φ ∧
      (∀ j : Fin (n - 1), φ (_root_.Braid.halfTwistClass j).unop =
        Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
      φ.ker = (FundamentalGroup.map (orbitProjection (Fin n) ℂ)
        (_root_.Braid.orderedBase n)).range ∧
      ∀ (e : TopCat.configurationSpace (Fin n) ℂ) (γ : Path (_root_.Braid.orderedBase n) e)
        (a : Path (_root_.Braid.planeBase n) (_root_.Braid.planeBase n)),
        (∀ t, a t = orbitProjection (Fin n) ℂ (γ t)) →
          e.1 = (_root_.Braid.orderedBase n).1 ∘
            ⇑(φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))) :=
  sorry

end RefAgreement.Braid
