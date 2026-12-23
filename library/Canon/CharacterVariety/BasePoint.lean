/-
Conjugacy classes of homomorphisms of a fundamental group, read at another base point.
-/
import Canon.CharacterVariety.HomVariety
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Classes of homomorphisms and the change of base point

For a group `π` and a Lie group `G`, the group `G` acts by conjugation, `(g · φ)(a) = g φ(a) g⁻¹`,
on the real-analytic variety `Hom(π, G)`; the quotient space is `Hom(π, G)/G`, and the class of `φ`
in it is written `[φ]`.

When `π = π₁(S, x₀)` is the fundamental group of a space, a class of `Hom(π, G)/G` can be read
at any other point `p` of `S`: a path from `x₀` to `p` identifies `π₁(S, p)` with `π`, and two
such identifications differ by an inner automorphism, which does not change the class.  One may
therefore speak of a homomorphism `π₁(S, p) → G` representing the class, although `π₁(S, p)` is
not identified with `π` in a preferred way.

## Main definitions

* `CharacterVariety.HomModConj π I G`: the quotient space `Hom(π, G)/G`, with
  `HomModConj.mk I φ` the class `[φ]`.
* `CharacterVariety.HomModConj.representativesAt c p`: the homomorphisms `π₁(S, p) → G` that
  represent the class `c` of `Hom(π₁(S, x₀), G)/G` at the point `p`.
-/

open scoped Manifold ContDiff

namespace CharacterVariety

universe u

variable (π : Type u) [Group π] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type u) [Group G]

/-- Conjugacy of homomorphisms `π → G`: the homomorphism `ψ` is related to `φ` when there is
`g` in `G` with `ψ(a) = g φ(a) g⁻¹` for all `a`. -/
def HomModConj.setoid : Setoid (π →* G) where
  r φ ψ := ∃ g : G, ∀ a, ψ a = g * φ a * g⁻¹
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => by rw [one_mul, inv_one, mul_one]⟩,
      fun ⟨g, h⟩ => ⟨g⁻¹, fun a => by rw [h, inv_inv, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left]⟩,
      fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, fun a => by simp only [h', h, mul_inv_rev, mul_assoc]⟩⟩

variable [TopologicalSpace G] [ChartedSpace H G]

/-- The quotient `Hom(π, G)/G` of the real-analytic variety `Hom(π, G)` by the action of `G` by
conjugation. -/
def HomModConj : Type u :=
  @Quotient (homVariety π I G) (HomModConj.setoid π G)

/-- `Hom(π, G)/G` has the quotient topology. -/
instance : TopologicalSpace (HomModConj π I G) :=
  @instTopologicalSpaceQuotient (homVariety π I G) (HomModConj.setoid π G) inferInstance

variable {π G}

/-- The class `[φ]` of the homomorphism `φ` in `Hom(π, G)/G`. -/
def HomModConj.mk (φ : π →* G) : HomModConj π I G :=
  Quotient.mk (HomModConj.setoid π G) φ

variable {I}

/-- The homomorphisms `π₁(S, p) → G` that represent, at the point `p`, a class `c` of
`Hom(π₁(S, x₀), G)/G`: those `ψ` for which some path from `x₀` to `p` makes `ψ`, composed with
the change of base point `π₁(S, x₀) ≅ π₁(S, p)` along the path, a member of `c`.

Writing `φ : π₁(S; p) → G` for a class `[φ]` means choosing an element of this set.  The
identification of `π₁(S, p)` with `π₁(S, x₀)` depends on the path, but the set does not: when
`x₀` and `p` are joined by a path it is a single conjugacy class of `Hom(π₁(S, p), G)`.

See more: goldman-invariant-functions p.15
Convention: `π` is `π₁(S, x₀)` for a chosen base point `x₀`; the class of `φ` is `HomModConj.mk I φ`, a point of the quotient space of the variety `homVariety π I G`; `S` may be any space and `G` any group which is a real manifold, a surface and a Lie group being the case of the source. If no path joins `x₀` to `p`, the set is empty. -/
def HomModConj.representativesAt {S : Type u} [TopologicalSpace S] {x₀ : S}
    (c : HomModConj (FundamentalGroup S x₀) I G) (p : S) : Set (FundamentalGroup S p →* G) :=
  {ψ | ∃ γ : Path x₀ p,
    HomModConj.mk I (ψ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom) = c}

end CharacterVariety
