import Canon.AlgebraicGeometry.Perverse.IntersectionHomology
import Canon.AlgebraicTopology.IntersectionHomology.Basic.Sanity

open CategoryTheory Limits Simplicial

noncomputable section

universe w

namespace Perversity

/-- Test (BBD §0): `m̄(2k) = k - 1`. -/
theorem middle_two_mul {n : ℕ} (k : ℕ) (h : 2 ≤ 2 * k) (h' : 2 * k ≤ n) :
    middle n ⟨2 * k, h, h'⟩ = k - 1 :=
  show (2 * k - 2) / 2 = k - 1 by omega

/-- The odd codimensions take the lower value: `m̄(2k + 1) = k - 1`. -/
theorem middle_two_mul_add_one {n : ℕ} (k : ℕ) (h : 2 ≤ 2 * k + 1) (h' : 2 * k + 1 ≤ n) :
    middle n ⟨2 * k + 1, h, h'⟩ = k - 1 :=
  show (2 * k + 1 - 2) / 2 = k - 1 by omega

/-- The middle perversity lies between the zero perversity and the top perversity `k - 2`. -/
theorem middle_le_top {n : ℕ} (k : Set.Icc 2 n) : middle n k ≤ k.1 - 2 :=
  show (k.1 - 2) / 2 ≤ k.1 - 2 from Nat.div_le_self _ _

/-- Non-instance: in dimension `4` the middle perversity is not the top perversity
(`m̄(4) = 1 ≠ 2`). -/
theorem middle_ne_top :
    middle 4 ≠ Pseudomanifold.Sanity.topPerversity 4 := fun h => by
  have := congrArg (fun p : Perversity 4 => p ⟨4, by norm_num, le_rfl⟩) h
  exact absurd this (by decide)

/-- Degenerate case: for `n < 2` the domain `{2, …, n}` is empty, so every perversity is the
middle perversity (the empty function). -/
theorem eq_middle_of_lt_two {n : ℕ} (hn : n < 2) (p : Perversity n) : p = middle n := by
  obtain ⟨f, _, _⟩ := p
  simp only [middle, Perversity.mk.injEq]
  funext k
  exact absurd (k.2.1.trans k.2.2) (by omega)

end Perversity

namespace Pseudomanifold

variable {X : Type w} [TopologicalSpace X] {n : ℕ}

/-- Characterisation: `IH_i(X)` is the perversity-`m̄` intersection homology with `ℚ`
coefficients. -/
theorem middleIntersectionHomology_eq (P : Pseudomanifold X n) (i : ℕ) :
    P.middleIntersectionHomology i = P.intersectionHomology ℚ (Perversity.middle n) i :=
  rfl

/-- Test (nonsingular case): with no singular strata (`X_i = ∅` for `i < n`), `IH_i(X)` is the
rational singular homology `H_i(X; ℚ)`. -/
theorem nonempty_middleIntersectionHomology_iso (P : Pseudomanifold X n)
    (hP : ∀ i < n, P.skeleton i = ∅) (i : ℕ) :
    Nonempty (P.middleIntersectionHomology i ≅
      (AlgebraicTopology.singularChainComplex ℚ X).homology i) :=
  Sanity.nonempty_intersectionHomology_iso ℚ P hP (Perversity.middle n) i

/-- Degenerate case: the empty pseudomanifold has `IH_i = 0`. -/
theorem isZero_middleIntersectionHomology_of_isEmpty [IsEmpty X] (P : Pseudomanifold X n)
    (i : ℕ) : IsZero (P.middleIntersectionHomology i) := by
  have he : ∀ j, IsEmpty ((TopCat.toSSet.obj (TopCat.of X)) _⦋j⦌) := fun j =>
    ⟨fun τ => IsEmpty.false ((TopCat.toSSetObjEquiv _ _ τ) (stdSimplex.vertex 0))⟩
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ (@ModuleCat.isZero_of_subsingleton _ _ _ ?_)
  exact ⟨fun a b => Subtype.ext (Finsupp.ext fun τ => (he i).elim τ)⟩

end Pseudomanifold

