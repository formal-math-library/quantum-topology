/-
Parities of the counts of triangles from finite lists of their domains.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateList
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Parities from lists of domains

For given vertices let every non-negative domain of a triangle of index zero that avoids the
basepoints be one of finitely many, each of which vanishes at test points where no other one does.
Then the rigid triangles split by these domains, so that odd numbers in each part make their
number congruent to the length of the list modulo two.  For paths near the complex structure every
generic set then holds one family with these parities at all the given vertices.

## Main definitions

* `FloerAnalysis.Surgery.HasOddCountAt`: odd counts along families tending to the constant one.
* `FloerAnalysis.Surgery.HasDomainList`: a list of the domains at given vertices with test points.

## Main results

* `FloerAnalysis.Surgery.ncard_rigidTriangles_of_list`: the parity for one family.
* `FloerAnalysis.Surgery.exists_nhds_forall_parity`: one family for all the vertices.
-/

noncomputable section

open Set Filter HeegaardFloer Manifold3
open scoped Manifold Topology

namespace FloerAnalysis.Surgery

variable {N : ℕ} {M : MultiDiagram N}

/-- The triangles of index zero in the classes of the families `i`, `j`, `l` at `x`, `y`, `v` that
have multiplicity zero at the points `D`. -/
def trianglesVanishingAt (M : MultiDiagram N) (i j l : Fin N)
    (K : ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x)
    (x y v : SymmetricProductSpace M.Surface M.d) (D : Set M.Surface) :
    Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d) :=
  {u | ∃ ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x y v,
    (∀ p ∈ D, IsTriangleMultiplicity p ψ 0) ∧
    (∀ μ, IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) ψ μ ↔
      μ = 0) ∧
    u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) K ψ}

/-- Along families that tend to the constant one at the complex structure, with paths that tend
to it, the triangles of index zero vanishing at `D` are eventually odd in number. -/
def HasOddCountAt (Δ : MultiAnalyticData M) (i j l : Fin N)
    (x y v : SymmetricProductSpace M.Surface M.d) (D : Set M.Surface) : Prop :=
  ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ)
      (SymmetricProductSpace M.Surface M.d),
    (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
    (∀ k, Tendsto (fun n => J n k) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)))) →
    ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d),
      (∀ n, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
      Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d)) →
      ∀ᶠ n in atTop, Odd (trianglesVanishingAt M i j l (K n) x y v D).ncard

/-- The test sets `D k` and the functions `f k` list the non-negative domains of index zero at
`x`, `y`, `v` that avoid the basepoints: each domain is one of them on the test sets, `f k` is zero
on `D k`, and every other one is non-zero somewhere there. -/
structure HasDomainList (M : MultiDiagram N) (i j l : Fin N)
    (x y v : SymmetricProductSpace M.Surface M.d) {κ : Type} (D : κ → Set M.Surface)
    (f : κ → M.Surface → ℤ) : Prop where
  /-- The test sets hold the basepoints. -/
  w_mem : ∀ k, range M.w ⊆ D k
  /-- They are off the three families. -/
  off : ∀ k, ∀ p ∈ D k,
    p ∉ circleSet (M.curve i) ∧ p ∉ circleSet (M.curve j) ∧ p ∉ circleSet (M.curve l)
  /-- Every domain of a class of index zero is one of the list on the test sets. -/
  list : ∀ g : M.Surface → ℤ, HS.IsTriangleDomain (M.curve i) (M.curve j) (M.curve l) x y v g →
    (∀ p ∈ range M.w, g p = 0) →
    (∀ p ∈ (univ \ (circleSet (M.curve i) ∪ circleSet (M.curve j))) \ circleSet (M.curve l),
      0 ≤ g p) →
    ∀ ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x y v, IsWFreeTriangle M.w ψ →
    (∀ μ, IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) ψ μ ↔
      μ = 0) →
    (∀ p, p ∉ circleSet (M.curve i) → p ∉ circleSet (M.curve j) → p ∉ circleSet (M.curve l) →
      ∀ m, IsTriangleMultiplicity p ψ m ↔ m = g p) →
    ∃ k, ∀ k', ∀ p ∈ D k', g p = f k p
  /-- Each is zero on its test set. -/
  zero : ∀ k, ∀ p ∈ D k, f k p = 0
  /-- The test sets tell them apart. -/
  separated : ∀ k k', k ≠ k' → ∃ p ∈ D k, f k' p ≠ 0

/-- **The parity for one family.**  With a list of the domains and odd numbers of triangles of
index zero vanishing at each test set, the rigid triangles are finite in number and congruent to
the length of the list modulo two. -/
theorem ncard_rigidTriangles_of_list (Δ : MultiAnalyticData M) {i j l : Fin N}
    {x y v : SymmetricProductSpace M.Surface M.d} {κ : Type} [Fintype κ]
    {D : κ → Set M.Surface} {f : κ → M.Surface → ℤ} (hlist : HasDomainList M i j l x y v D f)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    (hodd : ∀ k, Odd (trianglesVanishingAt M i j l K x y v (D k)).ncard) :
    ((rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w K
        x y v).ncard : ZMod 2) = (Fintype.card κ : ZMod 2) := by
  -- a triangle vanishing at a test set is rigid
  have hfree : ∀ k (ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x y v),
      (∀ p ∈ D k, IsTriangleMultiplicity p ψ 0) → IsWFreeTriangle M.w ψ := by
    intro k ψ hψ m n
    refine ⟨fun h => ?_, fun h => h ▸ hψ _ (hlist.w_mem k ⟨m, rfl⟩)⟩
    refine (existsUnique_isTriangleMultiplicity (fun c hc => ?_) (fun c hc => ?_)
      (fun c hc => ?_) ψ).unique h (hψ _ (hlist.w_mem k ⟨m, rfl⟩))
    all_goals exact M.w_notMem m _ (mem_iUnion.2 ⟨c, hc⟩)
  -- the domain of a rigid triangle is one of the list
  have hkey : ∀ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d))
      (ψ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
        (torus (range ∘ M.curve l)) x y v), IsWFreeTriangle M.w ψ →
      (∀ μ, IsTriangleIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) ψ μ ↔
        μ = 0) →
      u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) K ψ →
      ∃ k, ∀ k' p, p ∈ D k' → ∀ m, IsTriangleMultiplicity p ψ m ↔ m = f k p := by
    intro u ψ hψ hμ hu
    obtain ⟨g, hg, hgw, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
    obtain ⟨k, hk⟩ := hlist.list g hg hgw hnn ψ hψ hμ hmult
    refine ⟨k, fun k' p hp m => ?_⟩
    rw [← hk k' p hp]
    exact hmult p (hlist.off k' p hp).1 (hlist.off k' p hp).2.1 (hlist.off k' p hp).2.2 m
  have hsplit : rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) M.w K
      x y v = ⋃ k, trianglesVanishingAt M i j l K x y v (D k) := by
    ext u
    simp only [mem_iUnion]
    constructor
    · rintro ⟨ψ, hψ, hμ, hu⟩
      obtain ⟨k, hk⟩ := hkey u ψ hψ hμ hu
      exact ⟨k, ψ, fun p hp => (hk k p hp 0).2 (hlist.zero k p hp).symm, hμ, hu⟩
    · rintro ⟨k, ψ, hψ, hμ, hu⟩
      exact ⟨ψ, hfree k ψ hψ, hμ, hu⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun k => trianglesVanishingAt M i j l K x y v (D k)) := by
    intro k k' hne
    refine disjoint_left.2 ?_
    rintro u ⟨ψ, hψ, hμ, hu⟩ ⟨ψ', hψ', -, hu'⟩
    obtain ⟨h, e, -⟩ := hu
    obtain ⟨h', e', -⟩ := id hu'
    obtain rfl : ψ = ψ' := e.symm.trans e'
    obtain ⟨k₀, hk₀⟩ := hkey u ψ (hfree k ψ hψ) hμ hu'
    have hzero : ∀ {k₁}, (∀ p ∈ D k₁, IsTriangleMultiplicity p ψ 0) → k₀ = k₁ := by
      intro k₁ h₁
      by_contra hne'
      obtain ⟨p, hp, hp'⟩ := hlist.separated k₁ k₀ (Ne.symm hne')
      exact hp' ((hk₀ k₁ p hp 0).1 (h₁ p hp)).symm
    exact hne ((hzero hψ).symm.trans (hzero hψ'))
  have hfin : ∀ k, (trianglesVanishingAt M i j l K x y v (D k)).Finite := fun k => by
    by_contra hinf
    exact Nat.not_odd_zero (Set.Infinite.ncard hinf ▸ hodd k)
  rw [hsplit, Set.ncard_iUnion_of_finite hfin hdisj, finsum_eq_sum_of_fintype, Nat.cast_sum,
    Finset.sum_congr rfl fun k _ => (ZMod.natCast_eq_one_iff_odd).2 (hodd k)]
  simp

/-- **One family for all the vertices.**  Given lists of the domains and the odd counts, for paths
near the complex structure every generic set holds a family with the parities of the lists. -/
theorem exists_nhds_forall_parity (Δ : MultiAnalyticData M) {i j l : Fin N} {ι : Type*}
    [Finite ι] (x y v : ι → SymmetricProductSpace M.Surface M.d) {κ : ι → Type}
    [∀ a, Fintype (κ a)] {D : ∀ a, κ a → Set M.Surface} {f : ∀ a, κ a → M.Surface → ℤ}
    (hlist : ∀ a, HasDomainList M i j l (x a) (y a) (v a) (D a) (f a))
    (hodd : ∀ a k, HasOddCountAt Δ i j l (x a) (y a) (v a) (D a k)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ a, ((rigidTriangles (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) M.w K (x a) (y a) (v a)).ncard : ZMod 2) =
              (Fintype.card (κ a) : ZMod 2) := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine exists_nhds_forall_generic (hJ₀ i j).1 (hJ₀ j l).1 fun J hJ hlim K hK hKlim => ?_
  refine eventually_all.2 fun a => ?_
  filter_upwards [eventually_all.2 fun k => hodd a k J hJ hlim K hK hKlim] with n hn
  exact ncard_rigidTriangles_of_list Δ (hlist a) (hK n) hn

end FloerAnalysis.Surgery
