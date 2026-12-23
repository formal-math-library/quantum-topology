/-
The map of a tangle cobordism does not depend on its movie.
-/
import Canon.FurtherTheorems.TangleMovieMap

/-!
# Projective invariance for tangle cobordisms

Every movie of a tangle cobordism gives a morphism of the complexes of factorizations of Khovanov
and Rozansky, and any two movies give proportional ones.
-/

open FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleMovieMap

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G : Frame ε}

/-- Let `n` be a positive integer and let `S` be an oriented cobordism between two tangles in
general position, with the marked diagrams `D₀` and `D₁`.  Every movie `z` from `D₀` to `D₁` that
presents `S` has a map `C(z) : C(D₀) → C(D₁)⟨υ₁(S)⟩{υ₂(S)}`, a composite of isomorphisms of
Reidemeister moves and of the maps `ι`, `ε` and `η`.  If `φ` is a map of `z` and `φ'` is a map of
another such movie `z'`, then they differ by a nonzero rational factor: `s φ = t φ'` for integers
`s ≠ 0` and `t ≠ 0`.

Catalogue: qt-thm-w-part-khovanov-rozansky-3

See more: khovanov-rozansky-matrix-factorizations-i p.100
Convention: `C(D)` has a shift `⟨1⟩` for every crossing, which the source leaves out on p.82, but with its definitions there a kink changes the parity. -/
theorem exists_isMap_and_smul_eq_smul {n : ℕ} (hn : 0 < n) (S : TangleCobordism F.tangle G.tangle)
    (z : Movie F G) (hz : z.Presents S) :
    (∃ φ, z.IsMap n S φ) ∧ ∀ (z' : Movie F G) φ φ', z.IsMap n S φ → z'.IsMap n S φ' →
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ s • φ = t • φ' :=
  sorry

end FurtherTheorems.TangleMovieMap
