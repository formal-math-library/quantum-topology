/-
Non-repeating Milnor invariants classify string links up to link homotopy: statement.
-/
import Canon.Knot.DiscStringLink.Milnor

/-!
# The link-homotopy classification of string links

* `DiscStringLink.linkHomotopic_iff_milnorInvariant_eq`: non-repeating Milnor invariants are well
  defined and classify string links up to link homotopy.
-/

open unitInterval

namespace DiscStringLink

/-- **Non-repeating Milnor invariants classify string links up to link homotopy** (Habegger and
Lin).  Let `p` be `n ≥ 1` points of the open disc and `a` a system of arcs to them from a point
`b` of the circle.  For every string link over `p` and every sequence of pairwise distinct indices
`i₁, …, i_k, j` with `k ≥ 1` the invariant has exactly one value, and two string links are
link-homotopic if and only if all these invariants agree.

Catalogue: qt-thm-w-non-repeating-milnor-invariants-classify-string
Convention: interior points may touch the boundary of the cylinder during a link homotopy, which gives the same relation on string links.
First proved or stated (we believe): Habegger, Lin (1990), The classification of links up to link-homotopy. -/
theorem linkHomotopic_iff_milnorInvariant_eq {n : ℕ} (hn : 1 ≤ n) (p : Fin n ↪ openDisc)
    (b : puncturedDisc fun i => (p i : ℂ)) (hb : ‖(b : ℂ)‖ = 1) (a : Fin n → C(I, ℂ))
    (ha : IsArcSystem (fun i => (p i : ℂ)) b a) :
    (∀ L : Fin n → ℝ → ℂ × ℝ, IsSmoothStringLink (fun i => (p i : ℂ)) L →
      ∀ (J : List (Fin n)) (j : Fin n), J ≠ [] → (J ++ [j]).Nodup →
        ∃! μ : ℤ, IsMilnorInvariant (fun i => (p i : ℂ)) b a L J j μ) ∧
    ∀ L L' : Fin n → ℝ → ℂ × ℝ, IsSmoothStringLink (fun i => (p i : ℂ)) L →
      IsSmoothStringLink (fun i => (p i : ℂ)) L' →
      (LinkHomotopic (fun i => (p i : ℂ)) L L' ↔
        ∀ (J : List (Fin n)) (j : Fin n), J ≠ [] → (J ++ [j]).Nodup → ∀ μ μ' : ℤ,
          IsMilnorInvariant (fun i => (p i : ℂ)) b a L J j μ →
          IsMilnorInvariant (fun i => (p i : ℂ)) b a L' J j μ' → μ = μ') :=
  sorry

end DiscStringLink
