/-
Links related by pure braids, after Habiro, Claspers and finite type invariants of links, §5.3.
-/
import Canon.Clasper.Link
import Canon.Braid.Pure
import Canon.Braid.Representative
import Canon.Braid.Box
import Canon.Manifold.Orientation.Euclidean
import Mathlib.GroupTheory.Nilpotent

/-!
# Links related by pure braids

Stanford's relation on links: two links in an oriented 3-manifold are related by a pure braid
when, after an ambient isotopy of each of them, the second is obtained from the first by
replacing, inside an embedded cylinder that meets the first link in parallel strands, these
strands by the braid.  The braids of the `k`-th term of the lower central series of the pure
braid groups give the relation that Habiro calls `P'_k`-equivalence
(`Clasper.Link.PEquivalentUpToIsotopy` in `Canon.Clasper.PureBraidEquivalence`).

## Main definitions

* `Clasper.Link.IsBraidInsertion o γ γ' b`: the link `γ'` is obtained from the link `γ`, as the
  two links stand, by the insertion of the pure braid `b` in an embedded cylinder.
* `Clasper.Link.IsRelatedByBraid o γ γ' b`: the links `γ` and `γ'`, regarded up to ambient
  isotopy, are related by the pure braid `b`.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {a c : ℕ} {P : Fin a × Bool → M}

/-- The link `γ'` is obtained from the link `γ` of the same pattern in the oriented manifold
`M`, as the two links stand, by the insertion of the pure braid `b` on `n` strands: `n` parallel
strands of `γ`, inside an embedded cylinder, are replaced by a braid that represents `b`.

In full: there are a braid `β` in the standard box `Braid.braidBox n` whose class is `b`
(`Braid.IsGeometricBraidOf`), and a smooth map `i` from `ℝ³` to `M` whose differential is at
every point an isomorphism carrying the standard orientation of `ℝ³` to the orientation `o` of
`M`, and which is injective on the box, such that

* `γ` meets the image of the box exactly in the image of the trivial braid, the geometric braid
  of the empty word, which consists of `n` vertical segments;
* `γ'` meets the image of the box exactly in the image of `β`;
* outside the image of the box the two links coincide, component by component and with the
  orientations: for every arc and every circle there is an orientation-preserving change of
  parameter (a diffeomorphism of `[0, 1]` fixing `0`, respectively a diffeomorphism of the line
  commuting with the translation by `2π`) after which the two links are at the same point at
  every parameter at which one of them lies outside the image of the box.

Inside the box only the images are compared.  This is a relation between the two links
themselves: a link and a translate of it that is disjoint from it are not so related. -/
def IsBraidInsertion (o : Manifold.Orientation I M) (γ γ' : Link I M P c) {n : ℕ}
    (b : Braid.PureBraidGroup n) : Prop :=
  ∃ (β : Set (EuclideanSpace ℝ (Fin 3))) (i : EuclideanSpace ℝ (Fin 3) → M),
    Braid.IsGeometricBraidOf (b : Braid.BraidGroup n) β ∧
    ContMDiff (𝓡 3) I ∞ i ∧ (Manifold.Orientation.euclidean 3).Preserves o i ∧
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

/-- Two links `γ` and `γ'` of the same pattern in the oriented manifold `M`, regarded up to
ambient isotopy, are **related by the pure braid** `b` on `n` strands if some links `γ₀` and
`γ₀'`, ambient isotopic to `γ` and to `γ'` respectively by isotopies fixing the end points of
the arcs (`Clasper.Link.Equivalent`), are such that `γ₀'` is obtained from `γ₀` by the insertion
of `b` (`Clasper.Link.IsBraidInsertion`): for an embedded cylinder, `γ₀` meets the cylinder in
`n` parallel strands, the trivial braid, `γ₀'` meets it in a braid representing `b`, and the two
links coincide outside the cylinder, component by component and with their orientations.

The source states the condition on the cylinder only.  It verifies that the relation
`P'_k` built from this one is an equivalence relation by the fact that a pure braid in the
cylinder is a trivial tangle (habiro-claspers p.44), an argument about links up to ambient
isotopy, and its links of one pattern are oriented and have the same end points.

See more: habiro-claspers p.43
Convention: links are taken up to ambient isotopy fixing end points and coincide outside the cylinder as oriented, labelled links (both implicit in the source, see p.44); the cylinder is the standard box of braids, embedded by an orientation-preserving local diffeomorphism of `ℝ³`; any braid of class `b`. -/
def IsRelatedByBraid (o : Manifold.Orientation I M) (γ γ' : Link I M P c) {n : ℕ}
    (b : Braid.PureBraidGroup n) : Prop :=
  ∃ γ₀ γ₀' : Link I M P c, γ.Equivalent γ₀ ∧ γ'.Equivalent γ₀' ∧ γ₀.IsBraidInsertion o γ₀' b

end Link

end Clasper
