/-
Holomorphic curves with multiplicities in a symplectisation, described near each point.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# Curves with multiplicities

Limits of holomorphic curves in a symplectisation are given as closed subsets with multiplicities.
Near each of its points such a set is a union of finitely many injective holomorphic discs. The
almost complex structure `X` is invariant under translations; for a compatible structure `J` of the
contact form `α` it is `FarFloer.Taubes.complexStructure α J`.

## Main definitions

* `EmbeddedContact.IsHolomorphicMap X U φ`: the map `φ` of a part of the plane is holomorphic.
* `EmbeddedContact.IsWeightedCurve X Ω m`: the function `m` is the multiplicity of such a set.
* `EmbeddedContact.cylinderWeight q`: the multiplicity of the cylinders over an orbit set.
* `EmbeddedContact.currentWeight 𝒞`: the multiplicity of a current.
* `EmbeddedContact.IsDiscCount Z c`: the function `c` counts intersections of discs with `Z`.
* `EmbeddedContact.TendstoCurve α X Ω Z c a m`: the sets `Z n` with the counts `c n`, moved down by
  `a n`, converge to the curve with multiplicity `m`.
* `EmbeddedContact.HasCurveEnds α X m σ q`: the ends of a curve in one direction.
* `EmbeddedContact.IsBrokenLimit α X Z c a 𝒞 r`: the sets `Z n` converge to the levels `𝒞 i`.
* `EmbeddedContact.action α q`: the action of an orbit set.
-/

universe u

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type u}

/-- The translation by `a` in the direction of the line. -/
def raise (a : ℝ) (p : ℝ × M) : ℝ × M := (p.1 + a, p.2)

open Classical in
/-- The multiplicity of the cylinders over the orbits of the orbit set `q`. -/
def cylinderWeight (q : Set M →₀ ℕ) (p : ℝ × M) : ℕ := ∑ C ∈ q.support with p.2 ∈ C, q C

open Classical in
/-- The multiplicity of the current `𝒞`: the sum over the components through a point. -/
def currentWeight (𝒞 : Set (ℝ × M) →₀ ℕ) (p : ℝ × M) : ℕ := ∑ S ∈ 𝒞.support with p ∈ S, 𝒞 S

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A map of the plane with the set of punctures `P`. -/
def planeMap (P : Finset ℂ) (φ : ℂ → ℝ × M) : Parametrisation M where
  Domain := ℂ
  punctures := P
  map := φ

/-- The function `c` counts, with signs and multiplicities, the intersections of discs with the set
`Z`. It does not change under motions of a disc that keep its boundary off `Z`, it changes sign with
the orientation of the disc, and it is the sum over smaller discs that contain all intersections. -/
structure IsDiscCount (Z : Set (ℝ × M)) (c : (ℂ → ℝ × M) → ℤ) : Prop where
  eq_of_eqOn (D D' : ℂ → ℝ × M) : EqOn D D' (closedBall 0 1) → c D = c D'
  eq_of_homotopy (H : ℝ × ℂ → ℝ × M) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ H →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ = 1 → H (t, z) ∉ Z) →
      c (fun z => H (0, z)) = c fun z => H (1, z)
  eq_neg (D : ℂ → ℝ × M) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
    (∀ z, ‖z‖ = 1 → D z ∉ Z) → c (fun z => D (conj z)) = -c D
  eq_sum (D : ℂ → ℝ × M) (B : Finset (ℂ × ℝ)) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
    (∀ b ∈ B, 0 < b.2 ∧ closedBall b.1 b.2 ⊆ ball 0 1) →
    ((B : Set (ℂ × ℝ)).PairwiseDisjoint fun b => closedBall b.1 b.2) →
    (∀ z, ‖z‖ ≤ 1 → D z ∈ Z → ∃ b ∈ B, z ∈ ball b.1 b.2) →
      c D = ∑ b ∈ B, c fun z => D (b.1 + b.2 * z)

variable [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (X : M → ℝ × Space →L[ℝ] ℝ × Space)

/-- The *action* of an orbit set: the sum of the periods of its orbits, with multiplicities. -/
def action (q : Set M →₀ ℕ) : ℝ :=
  ∑ C ∈ q.support, q C * sInf {T | ∃ γ, Manifold3.IsReebOrbit α γ T ∧ range γ = C}

/-- The map `φ` is smooth and holomorphic on the open set `U` of the plane. -/
def IsHolomorphicMap (U : Set ℂ) (φ : ℂ → ℝ × M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ U ∧
    ∀ z ∈ U, ∀ h, curveDeriv (planeMap ∅ φ) z (Complex.I * h) =
      X (φ z).2 (curveDeriv (planeMap ∅ φ) z h)

/-- In the open set `Ω` the support of `m` is near each point the union of finitely many injective
holomorphic discs through it, which meet only there. On each of them `m` is constant off the point,
and its value at the point is the sum of these constants. -/
def IsWeightedCurve (Ω : Set (ℝ × M)) (m : ℝ × M → ℕ) : Prop :=
  ∀ p ∈ Ω, ∃ (n : ℕ) (φ : Fin n → ℂ → ℝ × M) (k : Fin n → ℕ),
    (∀ j, 0 < k j ∧ φ j 0 = p ∧ IsHolomorphicMap X (ball 0 1) (φ j)) ∧
    InjOn (fun x : Fin n × ℂ => φ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}} ∧
    (∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, φ j z ≠ p ∧ m (φ j z) = k j) ∧
    (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 p, m q ≠ 0 → ∃ j, ∃ z ∈ U, φ j z = q) ∧ m p = ∑ j, k j

/-- In the open set `Ω` the sets `Z n`, moved down by `a n`, converge to the support of `m`, and the
numbers `c n` of intersections with discs converge to those with the curve of multiplicity `m`, for
discs that meet it in one point, which is regular, across it. -/
structure TendstoCurve (Ω : Set (ℝ × M)) (Z : ℕ → Set (ℝ × M)) (c : ℕ → (ℂ → ℝ × M) → ℤ)
    (a : ℕ → ℝ) (m : ℝ × M → ℕ) : Prop where
  eventually_notMem (K : Set (ℝ × M)) : IsCompact K → K ⊆ Ω → (∀ p ∈ K, m p = 0) →
    ∀ᶠ n in atTop, ∀ p ∈ K, raise (a n) p ∉ Z n
  eventually_eq (φ D : ℂ → ℝ × M) : IsHolomorphicMap X (ball 0 1) φ →
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D → MapsTo D (closedBall 0 1) Ω → D 0 = φ 0 →
    (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 → m q = m (φ 0) ∧ ∃ z ∈ U, φ z = q) →
    (∀ z ∈ closedBall (0 : ℂ) 1, m (D z) ≠ 0 ↔ z = 0) → intersectionSign α φ D 0 0 ≠ 0 →
      ∀ᶠ n in atTop, c n (fun z => raise (a n) (D z)) = intersectionSign α φ D 0 0 * m (φ 0)

/-- At plus infinity for `σ = 1`, at minus infinity for `σ = -1`, the curve with multiplicity `m`
consists of finitely many disjoint half-cylinders. Each is an end at a cover of a closed orbit, and
with their multiplicities they add up to the orbit set `q`. -/
def HasCurveEnds (m : ℝ × M → ℕ) (σ : ℤˣ) (q : Set M →₀ ℕ) : Prop :=
  ∃ (l : ℕ) (ψ : Fin l → ℂ → ℝ × M) (k d : Fin l → ℕ) (C : Fin l → Set M) (R : ℝ),
    (∀ j, 0 < k j ∧ IsHolomorphicMap X (ball 0 1 \ {0}) (ψ j) ∧
      (planeMap {0} (ψ j)).IsEnd α (0 : ℂ) σ (C j) (d j) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ {0}, m (ψ j z) = k j) ∧
    InjOn (fun x : Fin l × ℂ => ψ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}} ∧
    (∀ p, R < (σ : ℤ) * p.1 → m p ≠ 0 → ∃ j, ∃ z ∈ closedBall (0 : ℂ) (1 / 2) \ {0}, ψ j z = p) ∧
    q = ∑ j, Finsupp.single (C j) (k j * d j)

/-- The sets `Z n` with the counts `c n` converge to a broken current: at the heights `a n i`, which
move apart, they converge to the current `𝒞 i` from `r (i + 1)` to `r i`, and in between to the
cylinders over these orbit sets. -/
structure IsBrokenLimit (Z : ℕ → Set (ℝ × M)) (c : ℕ → (ℂ → ℝ × M) → ℤ) {k : ℕ}
    (a : ℕ → Fin k → ℝ) (𝒞 : Fin k → Set (ℝ × M) →₀ ℕ) (r : Fin (k + 1) → Set M →₀ ℕ) :
    Prop where
  isTamedCurrent (i : Fin k) : IsTamedCurrent α X (r i.succ) (r i.castSucc) (𝒞 i)
  action_lt (i : Fin k) : action α (r i.castSucc) < action α (r i.succ)
  tendsto_sub (i j : Fin k) : i < j → Tendsto (fun n => a n j - a n i) atTop atTop
  tendstoCurve (i : Fin k) :
    TendstoCurve α X univ Z c (fun n => a n i) (currentWeight (𝒞 i))
  tendstoCurve_between (φ : ℕ → ℕ) (b : ℕ → ℝ) (j : Fin (k + 1)) : StrictMono φ →
    (∀ i : Fin k, i.castSucc < j → Tendsto (fun n => b n - a (φ n) i) atTop atTop) →
    (∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a (φ n) i - b n) atTop atTop) →
      TendstoCurve α X univ (Z ∘ φ) (c ∘ φ) b (cylinderWeight (r j))

end EmbeddedContact
