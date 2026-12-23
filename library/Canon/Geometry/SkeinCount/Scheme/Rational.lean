/-
Skein-valued counts with rational weights.
-/
import Canon.Geometry.SkeinCount.Scheme

/-!
# Rational weights

The maps of an adequate perturbation scheme have rational weights, and the scheme is *integral* if
these are integers.  The count of a scheme with rational weights is a series with rational
coefficients.

## Main definitions

* `SkeinsOnBranes.RationalSkein`: the completed framed skein with rational coefficients.
* `SkeinsOnBranes.PerturbationScheme.IsRationallyAdequate`: adequacy for rational weights.
* `SkeinsOnBranes.PerturbationScheme.IsRationalCount`: the skein-valued count for rational weights.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

section Skein

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ F HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]

/-- The formal series `∑_{n ≥ n₀} z^n x_n`, each `x_n` a combination over `ℚ[a_j^±]` of framed
oriented links up to isotopy. -/
def RationalSeries : Type _ :=
  HahnSeries ℤ (Skein.OrientedLinkClass IM M →₀ AddMonoidAlgebra ℚ (ConnectedComponents M →₀ ℤ))
deriving AddCommGroup, Module ℚ

variable {IM M}

/-- A combination of links over `ℤ[a_j^±]` as one over `ℚ[a_j^±]`. -/
def rationalLinks : (Skein.OrientedLinkClass IM M →₀ FramingRing M) →+
    (Skein.OrientedLinkClass IM M →₀ AddMonoidAlgebra ℚ (ConnectedComponents M →₀ ℤ)) :=
  Finsupp.mapRange.addMonoidHom
    (AddMonoidAlgebra.mapRingHom (ConnectedComponents M →₀ ℤ) (Int.castRingHom ℚ)).toAddMonoidHom

variable [IsManifold IM ∞ M]

/-- The rational series which vanish: below each degree, some multiple of the series is one with
integral coefficients that the skein relations generate. -/
def rationalClosure (o : Manifold.Orientation IM M) : Submodule ℚ (RationalSeries IM M) where
  carrier := {f | ∀ N : ℤ, ∃ k : ℤ, k ≠ 0 ∧ ∃ g ∈ relationClosure o, ∀ n < N,
    k • f.coeff n = rationalLinks (g.coeff n)}
  zero_mem' _ := ⟨1, one_ne_zero, 0, Submodule.zero_mem _, fun _ _ =>
    (smul_zero _).trans (map_zero rationalLinks).symm⟩
  add_mem' {f f'} hf hf' N := by
    obtain ⟨k, hk, g, hg, h⟩ := hf N
    obtain ⟨k', hk', g', hg', h'⟩ := hf' N
    refine ⟨k * k', mul_ne_zero hk hk', k' • g + k • g',
      add_mem (zsmul_mem hg _) (zsmul_mem hg' _), fun n hn => ?_⟩
    show (k * k') • (f.coeff n + f'.coeff n) = rationalLinks (k' • g.coeff n + k • g'.coeff n)
    rw [map_add, map_zsmul, map_zsmul, ← h n hn, ← h' n hn, smul_add, mul_comm k k', mul_smul,
      mul_comm k' k, mul_smul]
  smul_mem' r f hf N := by
    obtain ⟨k, hk, g, hg, h⟩ := hf N
    refine ⟨k * r.den, mul_ne_zero hk (by exact_mod_cast r.den_ne_zero), r.num • g,
      zsmul_mem hg _, fun n hn => ?_⟩
    show (k * (r.den : ℤ)) • r • f.coeff n = rationalLinks (r.num • g.coeff n)
    rw [map_zsmul, ← h n hn, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ r.num,
      ← Int.cast_smul_eq_zsmul ℚ k, smul_smul, smul_smul]
    congr 1
    push_cast
    rw [mul_assoc, mul_comm (r.den : ℚ), Rat.mul_den_eq_num, mul_comm]

/-- The **completed framed skein with rational coefficients** of an oriented three-manifold `M`: the
formal sums `∑_{n ≥ n₀} z^n x_n`, with each `x_n` a combination over `ℚ[a_j^±]` of framed oriented
links, modulo the `z`-adic closure of the skein relations, which are those of `CompletedSkein`.

See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.15
Convention: completed in z, so that z-adically convergent sums of relations vanish. -/
def RationalSkein (o : Manifold.Orientation IM M) : Type _ :=
  RationalSeries IM M ⧸ rationalClosure o
deriving AddCommGroup, Module ℚ

/-- The class of a series in the completed skein with rational coefficients. -/
def RationalSkein.mk (o : Manifold.Orientation IM M) : RationalSeries IM M →ₗ[ℚ] RationalSkein o :=
  (rationalClosure o).mkQ

end Skein

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

namespace PerturbationScheme

variable {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  (S : PerturbationScheme B.toBraneFamily A)

/-- The path `γ` has **codimension one transversality for the rational weights** `w`: without
weights it is as in `IsGenericPath`, near each map from a smooth domain the weights are those of an
oriented arc, and at each crossing they fit the curves near it and near its nodal curve (*gluing*).

See more: ekholm-shende-skeins-branes p.25
Convention: unbranched (p.26), as for `IsGenericPath`. -/
structure IsWeightedPath (w : S.Param → S.Point → ℚ) {a b : S.Param} (γ : Path a b) : Prop where
  /-- The conditions on the maps alone, with the weight zero. -/
  isGenericPath : S.IsGenericPath 0 γ
  /-- Near each map from a smooth domain there is a weighted oriented arc. -/
  hasWeightedArc : ∀ q : S.over γ.extend, (S.curve q.1.2).nodes = ∅ →
    S.HasWeightedArc w γ.extend q
  /-- Each crossing is of one of three kinds for these weights. -/
  gluing : ∀ q ∈ S.crossings γ.extend,
    IsHyperbolicCrossing B.toBraneFamily S.time S.curve S.moduli w γ.extend q.1.1 q.1.2 ∨
      IsEllipticCrossing B.toBraneFamily S.time S.curve S.moduli w γ.extend q.1.1 q.1.2 ∨
      IsFramingChange B.toBraneFamily S.time S.curve S.moduli γ.extend q.1.1 q.1.2

/-- The scheme is **adequate for the rational weights** `w`, with `P` for the set `P°` of its
regular parameters.  The maps alone satisfy the conditions of `IsAdequate`, in which the weight zero
fits always; the weights are locally constant over a path of regular parameters, and fit a path with
codimension one transversality between any two of them.  The scheme is integral if the weights are
integers, and then this is `IsAdequate`.

See more: ekholm-shende-skeins-branes p.24
See more: ekholm-shende-skeins-branes p.25
See more: ekholm-shende-skeins-branes p.40
Convention: P° and the weights are named; unbranched (p.26); for a moving brane. -/
structure IsRationallyAdequate (P : Set S.Param) (w : S.Param → S.Point → ℚ) : Prop where
  /-- The conditions on the maps alone. -/
  isAdequate : S.IsAdequate P 0
  /-- The weights are locally constant over a path of regular parameters. -/
  isLocallyConstant : ∀ (a b : S.Param) (γ : Path a b), (∀ t, γ t ∈ P) →
    IsLocallyConstant (fun q : S.over γ => w (γ q.1.1) q.1.2)
  /-- Two regular parameters are joined by a path which the weights fit. -/
  exists_path : ∀ a ∈ P, ∀ b ∈ P, ∃ γ : Path a b, S.IsWeightedPath w γ

/-- The scheme is adequate for the rational weights `w`, with `P` for the set of its regular
parameters, and the element `x` of the completed skein with rational coefficients **is the
skein-valued count** at the regular parameter `l`: there are finitely many maps of each Euler
characteristic, and `x` is the class of the series `∑ w(u) z^{-χ(u)} a^(u·L) ⟨∂u⟩` over the maps `u`
of that parameter, with boundaries framed by `ξ`.

See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.14
Convention: as for `IsSkeinCount`, any bands that frame ∂u; that there are finitely many maps for each χ is asked directly; there is no count off regular parameters. -/
def IsRationalCount (P : Set S.Param) (w : S.Param → S.Point → ℚ) (l : S.Param)
    (x : RationalSkein B.orientation) : Prop :=
  S.IsRationallyAdequate P w ∧ l ∈ P ∧
    (∀ n : ℤ, {c ∈ S.moduli l | (S.curve c).smoothedEuler = n}.Finite) ∧
    ∃ f : RationalSeries IM M, S.HasCoefficients w l f.coeff ∧ RationalSkein.mk B.orientation f = x

end PerturbationScheme

end SkeinsOnBranes
