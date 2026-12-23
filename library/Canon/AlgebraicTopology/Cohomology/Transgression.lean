import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.GroupTheory.Index

/-!
# The transgression of a universal principal bundle

For a universal bundle `P` of a topological group `G` a class `w` of degree `n + 1` of the base
gives classes of degree `n` of the group: a cochain of the total space whose coboundary is the
pullback of a cocycle of `w` is restricted to a fibre.

## Main definitions

* `UniversalPrincipalBundle.normalisedTransgression`: the transgression map.
* `UniversalPrincipalBundle.IsUniversallyTransgressive`: the classes that it reaches.
-/

universe u v

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TopCat

variable (F : Type v) [AddCommGroup F]

variable {X : TopCat.{u}} in
/-- The subgroup of the classes of `X` that are pulled back along `f` from classes of `Y`. -/
def pullbackImage {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) : AddSubgroup (X.singularCohomology F n) :=
  AddSubgroup.closure {x | ∃ (c : Y.singularCocycles F n)
    (h : pullCochain F f n c ∈ X.singularCocycles F n),
    (QuotientAddGroup.mk ⟨_, h⟩ : X.singularCohomology F n) = x}

end TopCat

namespace UniversalPrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : UniversalPrincipalBundle G) (F : Type v) [AddCommGroup F]

/-- The identification of `G` with the fibre through `e₀`: the point `e₀ · g` of the right
action, that is `g⁻¹ • e₀`. -/
def fibreInclusion (e₀ : P.E) : TopCat.of G ⟶ TopCat.of P.E :=
  TopCat.ofHom ⟨fun g => g⁻¹ • e₀, continuous_inv.smul continuous_const⟩

/-- The class `b` of the fibre is obtained from the class `w` of the base: some cocycle of `w`
pulls back to the coboundary of a cochain of the total space whose restriction to the fibre
through `e₀` is a cocycle of class `b`. -/
def IsTransgression (e₀ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1))
    (b : (TopCat.of G).singularCohomology F n) : Prop :=
  ∃ (ω : P.base.singularCocycles F (n + 1)) (β : (TopCat.of P.E).SimplexCochain F n)
    (hβ : TopCat.pullCochain F (P.fibreInclusion e₀) n β ∈ (TopCat.of G).singularCocycles F n),
    QuotientAddGroup.mk ω = w ∧
      (TopCat.of P.E).singularCoboundary F n β = TopCat.pullCochain F P.proj (n + 1) ω ∧
      QuotientAddGroup.mk ⟨_, hβ⟩ = b

open Classical in
/-- The transgression map `T`, from the classes of degree `n + 1` of the base to the classes of
degree `n` of the group: the class of the restriction to the fibre through `e₀` of a cochain
whose coboundary is the pullback of a cocycle of `w`, chosen to vanish in the cohomology of the
point `1` of the group. For `n ≥ 1` this last clause is empty and exactly one class arises; for
`n = 0` it singles out one of the classes that differ by constants.

See more: standard textbooks
Convention: `G` is identified with the fibre by `g ↦ e₀ · g = g⁻¹ • e₀`, the right action of the bundle; the degree `n` is that of the image, the source's `k` being `n + 1`; at `n = 0`, outside the source's range, the value is the one class that vanishes at the neutral element. -/
def normalisedTransgression (e₀ : P.E) (n : ℕ) (w : P.base.singularCohomology F (n + 1)) :
    (TopCat.of G).singularCohomology F n :=
  if h : ∃ b, P.IsTransgression F e₀ n w b ∧ ∃ c : (TopCat.of G).singularCocycles F n,
      QuotientAddGroup.mk c = b ∧ TopCat.pullCochain F
        (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (1 : G))) n c ∈
          (TopCat.of PUnit.{u + 1}).singularCoboundaries F n
  then h.choose else 0

/-- The class `b` of the group is universally transgressive: it is obtained by transgression from
some class of the base, whichever point identifies the group with a fibre.

See more: standard textbooks
Convention: any coefficient group and any degree are allowed; the source's case is integer coefficients and positive degree, where the classes are those in the image of `T`. -/
def IsUniversallyTransgressive {n : ℕ} (b : (TopCat.of G).singularCohomology F n) : Prop :=
  ∀ e₀ : P.E, ∃ w, P.IsTransgression F e₀ n w b

/-- The transgression from degree `4` of the base to degree `3` of the group, integrally. -/
def transgressionFour (e₀ : P.E) :
    P.base.singularCohomology ℤ 4 → (TopCat.of G).singularCohomology ℤ 3 :=
  P.normalisedTransgression ℤ e₀ 3

variable {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- The map of bases induced by a map of bundles over a homomorphism of the groups. -/
def baseMap (P' : UniversalPrincipalBundle G') (π : G' →* G) (φ : C(P'.E, P.E))
    (hφ : ∀ g x, φ (g • x) = π g • φ x) : P'.base ⟶ P.base :=
  TopCat.ofHom ⟨Quotient.map' φ fun x y h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨π g, (hφ g y).symm⟩),
    φ.continuous.quotient_map' _⟩

/-- The index of the classes pulled back along the induced map of bases, in degree `4`. -/
def quantizationIndex (P' : UniversalPrincipalBundle G') (π : G' →* G) (φ : C(P'.E, P.E))
    (hφ : ∀ g x, φ (g • x) = π g • φ x) : ℕ :=
  (TopCat.pullbackImage ℤ (P.baseMap P' π φ hφ) 4).index

end UniversalPrincipalBundle
