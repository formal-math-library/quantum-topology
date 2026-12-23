/-
Stanford's equivalence of links by insertion of pure braid commutators, for links regarded up to
ambient isotopy, after Habiro, Claspers and finite type invariants of links, §5.3.
-/
import Canon.Clasper.PureBraid

/-!
# `P'_k`-equivalence of links up to ambient isotopy

Two links in a 3-manifold are related by a pure braid when, after an ambient isotopy of each of
them, the second is obtained from the first by replacing parallel strands inside an embedded
cylinder by the braid.  They are `P'_k`-equivalent when they are so related by a braid in the
`k`-th term of the lower central series of a pure braid group.  The manifold need not be
orientable and no orientation of it enters: the cylinder is any embedded one.

## Main definitions

* `Clasper.Link.IsCylinderReplacement γ γ' n β i`: the link `γ'` is `γ` with the vertical
  segments of the cylinder `i '' Braid.braidBox n` replaced by the image of `β`.
* `Clasper.Link.PEquivalentUpToIsotopy k γ γ'`: the links `γ` and `γ'`, regarded up to ambient
  isotopy, are `P'_k`-equivalent.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- The link `γ'` is obtained from the link `γ` of the same pattern, as the two links stand, by
putting the subset `β` of the standard box in place of `n` parallel strands of `γ`, through the
map `i` of `ℝ³` to `M`:

* `i` is smooth, its differential is bijective at every point and it is injective on the box, so
  that it embeds the box in the interior of `M` as a cylinder, with either orientation;
* `γ` meets the cylinder exactly in the image of the `n` vertical segments, the geometric braid
  of the empty word, and `γ'` meets it exactly in the image of `β`, both as subsets, the
  directions in which the strands are traversed being left free;
* outside the cylinder the two links coincide as oriented links with labelled components: for
  every arc and every circle there is an orientation-preserving change of parameter after which
  the two links are at the same point at every parameter at which one of them lies outside. -/
def IsCylinderReplacement (γ γ' : Link I M P c) (n : ℕ)
    (β : Set (EuclideanSpace ℝ (Fin 3))) (i : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ContMDiff (𝓡 3) I ∞ i ∧ (∀ x, Function.Bijective (mfderiv (𝓡 3) I i x)) ∧
    Set.InjOn i (Braid.braidBox n) ∧
    γ.carrier ∩ i '' Braid.braidBox n =
      i '' Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) ∧
    γ'.carrier ∩ i '' Braid.braidBox n = i '' β ∧
    (∀ j, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧
      ∀ t, γ.arc j (φ t) ∉ i '' Braid.braidBox n ∨ γ'.arc j t ∉ i '' Braid.braidBox n →
        γ'.arc j t = γ.arc j (φ t)) ∧
    ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧
      ∀ s, γ.toFun j (φ s) ∉ i '' Braid.braidBox n ∨ γ'.toFun j s ∉ i '' Braid.braidBox n →
        γ'.toFun j s = γ.toFun j (φ s)

/-- **`P'_k`-equivalence** (Stanford) of two links `γ` and `γ'` of the same pattern in the
3-manifold `M`, the links being regarded up to ambient isotopy.

There are a number `n ≥ 0`, a pure braid `b` in the `k`-th term of the lower central series of
the pure braid group on `n` strands, a geometric braid `β` of class `b` in the standard box, and
links `γ₀` and `γ₀'`, ambient isotopic to `γ` and to `γ'` by isotopies that fix the end points
of the arcs, such that for some embedding `i` of the box into `M` the link `γ₀` meets the
cylinder in `n` parallel strands, the trivial braid, `γ₀'` meets it in `i '' β`, and the two
links coincide outside the cylinder (`Clasper.Link.IsCylinderReplacement`).  The lower central
series is numbered from `1`: its first term is the whole pure braid group, and each further term
is the commutator of the group with the preceding term; so its `k`-th term is Mathlib's
`Subgroup.lowerCentralSeries` of the subgroup of pure braids at the index `k - 1`.

No orientation of `M` is a datum, and `M` may be non-orientable.  For an oriented `M`, where
embeddings of 3-manifolds are taken orientation-preserving (habiro-claspers p.6), nothing
changes: a cylinder embedded with the other orientation is one embedded with the given
orientation that carries the mirror image of the braid, and every term of the lower central
series is closed under mirror images.

That the links coincide outside the cylinder with their labels and orientations is what the
source means by two links of one pattern: with equal subsets of `M` only, a link would be
equivalent to the same link with the labels of its components exchanged, which
`C_k`-equivalence does not allow.

The manifold is a 3-manifold: its model space `E` has dimension three.  In the other dimensions,
of which the source does not speak, no two links are so equivalent.  For `k = 0`, where the
source defines no term, the relation is the one for `k = 1`.

See more: habiro-claspers p.43
Convention: any 3-manifold (model space of dimension 3; else nothing is related), no orientation: on an oriented one the cylinder may be taken positive; cylinders lie in the interior; outside, links agree with labels and directions, as links of one pattern; isotopies fix ends; `k = 0` is `k = 1`; the `k`-th term is `lowerCentralSeries` at `k - 1`. -/
def PEquivalentUpToIsotopy [IsManifold I ∞ M] (k : ℕ) (γ γ' : Link I M P c) : Prop :=
  Module.finrank ℝ E = 3 ∧ ∃ (n : ℕ) (b : Braid.PureBraidGroup n),
    (b : Braid.BraidGroup n) ∈ (Braid.PureBraidGroup n).lowerCentralSeries (k - 1) ∧
      ∃ (γ₀ γ₀' : Link I M P c) (β : Set (EuclideanSpace ℝ (Fin 3)))
        (i : EuclideanSpace ℝ (Fin 3) → M),
        γ.Equivalent γ₀ ∧ γ'.Equivalent γ₀' ∧
          Braid.IsGeometricBraidOf (b : Braid.BraidGroup n) β ∧
          γ₀.IsCylinderReplacement γ₀' n β i

end Link

end Clasper
