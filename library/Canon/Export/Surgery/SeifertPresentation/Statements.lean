/-
Seifert manifolds are surgeries on the standard links of continued fractions.
-/
import Canon.Export.Surgery.SeifertSurgeryLink
import Canon.Kirby.Surgery
import Canon.Manifold3.SeifertInvariants
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Surgery presentations of Seifert manifolds

A closed oriented Seifert manifold over an orientable base is integral surgery on the standard
link built from continued fractions of its invariants.
-/

open scoped Manifold ContDiff

namespace Export

/-- Let `M` be a closed oriented 3-manifold with a Seifert fibration whose base is orientable of
genus `g` and whose exceptional fibres, `n` of them, have the invariants `(p i, q i)`, each torus
oriented as the boundary of its tube. Then there are sequences `c i` such that, with numerator and
denominator read from the first column of the product of the matrices `[[a, -1], [1, 0]]` over the
entries `a` of a sequence: the pair of `c i` is `(p i, q i)` or `(-p i, -q i)`; every entry after
the first is at least `2`; no final segment has numerator `0`; and `M` is integral surgery on the
standard framed link of these chains and `g` handles, its central unknot framed `0`.

Catalogue: qt-thm-w-export-exists-seifertmodel-ispresentedby
Convention: the `q i` are those of a section extending over a regular fibre (`b = 0`), so genus and pairs are all the invariants given; tori oriented as tube boundaries make them those of `SeifertFibration.HasInvariants` for `o`, coprimality included; the base is orientable, as the handles require. -/
theorem exists_seifertModel_isPresentedBy {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (S : Manifold3.SeifertFibration M)
    (g n : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hinv : S.HasInvariants o ⟨0, true, g, Finset.univ.val.map fun i => (p i, q i)⟩) :
    ∃ c : Fin n → List ℤ,
      (∀ i,
        ((((c i).map fun a => !![a, -1; 1, 0]).prod 0 0 = (p i : ℤ) ∧
            ((c i).map fun a => !![a, -1; 1, 0]).prod 1 0 = q i) ∨
          (((c i).map fun a => !![a, -1; 1, 0]).prod 0 0 = -(p i : ℤ) ∧
            ((c i).map fun a => !![a, -1; 1, 0]).prod 1 0 = -q i))) ∧
      (∀ i, ∀ a ∈ (c i).tail, 2 ≤ a) ∧
      (∀ i, ∀ t : List ℤ, t <:+ c i → (t.map fun a => !![a, -1; 1, 0]).prod 0 0 ≠ 0) ∧
      ∃ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (1 + (List.ofFn c).flatten.length + 2 * g),
        IsSeifertSurgeryLink (List.ofFn c) g 0 L ∧ Kirby.IsSurgery L M o :=
  sorry

end Export
