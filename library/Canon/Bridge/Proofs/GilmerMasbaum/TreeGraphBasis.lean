/-
The rescaled graph-like vectors of lollipop trees of any bracketing.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TreeGraphVector
import Canon.Lemmas.GilmerMasbaum.BlockChange

/-!
# Bases of graph-like vectors of trees

For fixed loops and sticks the trees of a bracketing and the combs differ by a change unimodular
over the subring, and the loops act linearly.  So when the rescaled graph-like vectors of combs
are a basis of a lattice, so are those of the trees of any bracketing, with the same exponents.

## Main results

* `Canon.BHMVPlanar.exists_treeGraphBasis`.
-/

noncomputable section

open Finset Module
open Canon.TL (truncatedCG colourPaths)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {g m : ℕ} {A : ℂˣ} {δ : ℂ} {τ : Bracketing}

/-- The stick of a leaf is even and at most twice its loop. -/
theorem TreeColouring.leaf_spec (y : TreeColouring τ m g) (j : Fin g) :
    y.1.2.leafColour j % 2 = 0 ∧ y.1.2.leafColour j / 2 ≤ y.1.1 j := by
  have h := y.2.2 j j.isLt
  rw [loopsExt, dif_pos j.isLt, truncatedCG] at h
  split_ifs at h with hc
  simp only [Fin.eta] at hc
  omega

open scoped Classical in
/-- **Trees of any bracketing.**  With the rescaled graph-like vectors of combs, those of the
coloured trees of a bracketing are a basis with the same span over the subring. -/
theorem exists_treeGraphBasis (hm : 1 ≤ m)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0) {O : Subring ℂ} (hδO : δ ∈ O)
    (hO : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ O ∧ (qInt (A ^ 2) d)⁻¹ ∈ O)
    (hτ : τ.size = g) {h : ℂ}
    (b : Basis (LollipopPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g]))
    (hb : ∀ x, b x = (h ^ x.exponent)⁻¹ • graphVector A hδ0 x) :
    ∃ f : Basis (TreeColouring τ m g) ℂ (bhmvStateSpace ℂ A [g]),
      (∀ y, f y = (h ^ y.exponent)⁻¹ • treeGraphVector A hδ0 y) ∧
      Submodule.span O (Set.range f) = Submodule.span O (Set.range b) := by
  -- loops and sticks
  let κ := {p : (Fin g → Fin m) × (Fin g → Fin (2 * m - 1 + 1)) //
    ∀ j, truncatedCG (2 * m - 1) (p.1 j) (p.1 j) (p.2 j) = 1}
  have hκ : ∀ (i : κ) (j : Fin g), (i.1.2 j : ℕ) % 2 = 0 ∧ (i.1.2 j : ℕ) / 2 ≤ i.1.1 j :=
    fun i j => by
      have h := i.2 j
      rw [truncatedCG] at h
      split_ifs at h with hc
      omega
  let c : κ → Fin g → Fin m := fun i j =>
    ⟨(i.1.2 j : ℕ) / 2, (hκ i j).2.trans_lt (i.1.1 j).isLt⟩
  let s : κ → ℕ → ℕ := fun i t => if ht : t < g then (i.1.2 ⟨t, ht⟩ : ℕ) else 0
  have hsj : ∀ (i : κ) (j : Fin g), s i j = i.1.2 j := fun i j => dif_pos j.isLt
  have hcs : ∀ (i : κ), ∀ t < g,
      truncatedCG (2 * m - 1) (loopsExt (c i) t) (loopsExt (c i) t) (s i t) = 1 := fun i t ht => by
    have h1 := hκ i ⟨t, ht⟩
    have h2 := (i.1.1 ⟨t, ht⟩).isLt
    simp only [s, c, loopsExt, dif_pos ht, truncatedCG]
    rw [if_pos (by omega)]
  let X : κ → Type := fun i =>
    {x : LollipopPath (2 * m - 1) m g // x.1.1 = c i ∧ ∀ t < g, x.sticks t = s i t}
  let Y : κ → Type := fun i => τ.colourings (2 * m - 1) (s i) 0
  have hXs : ∀ (i : κ) (x : X i), x.1.1.2.1 = i.1.2 := fun i x => funext fun j => Fin.ext (by
    have := x.2.2 j j.isLt
    rwa [hsj, LollipopPath.sticks, dif_pos j.isLt] at this)
  -- the combs
  let EX : (Σ i, X i) → LollipopPath (2 * m - 1) m g := fun p =>
    ⟨(p.1.1.1, p.1.1.2, p.2.1.1.2.2), p.1.2, by
      have := p.2.1.2.2
      rwa [hXs p.1 p.2] at this⟩
  have hhalve : ∀ p, (EX p).halve = p.2.1 := fun p => Subtype.ext (Prod.ext p.2.2.1.symm
    (Prod.ext (hXs p.1 p.2).symm rfl))
  have hEX : Function.Bijective EX := by
    refine ⟨fun p q e => ?_, fun x => ⟨⟨⟨(x.1.1, x.1.2.1), x.2.1⟩,
      ⟨x.halve, rfl, fun t ht => ?_⟩⟩, rfl⟩⟩
    · have hi : p.1 = q.1 := Subtype.ext (congrArg (fun z : LollipopPath (2 * m - 1) m g =>
        (z.1.1, z.1.2.1)) e)
      obtain ⟨i, u⟩ := p
      obtain ⟨i', u'⟩ := q
      obtain rfl : i = i' := hi
      have := congrArg LollipopPath.halve e
      rw [hhalve, hhalve] at this
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext this))
    · simp [LollipopPath.sticks, LollipopPath.halve, s, ht]
  -- the trees
  have hY : ∀ (i : κ) (T : Y i) (j : Fin g), T.1.leafColour j = i.1.2 j := fun i T j =>
    ((Bracketing.mem_colourings.1 T.2).2.2.2 j (hτ.symm ▸ j.isLt)).trans (hsj i j)
  let EY : (Σ i, Y i) → TreeColouring τ m g := fun p =>
    ⟨(p.1.1.1, p.2.1), by
      refine ⟨Bracketing.mem_colourings.2 ?_, fun t ht => ?_⟩
      · obtain ⟨h1, h2, h3, -⟩ := Bracketing.mem_colourings.1 p.2.2
        exact ⟨h1, h2, h3, fun t _ => rfl⟩
      · rw [loopsExt, dif_pos ht, hY p.1 p.2 ⟨t, ht⟩]
        exact p.1.2 ⟨t, ht⟩⟩
  have hEY : Function.Bijective EY := by
    refine ⟨fun p q e => ?_, fun y => ?_⟩
    · obtain ⟨i, u⟩ := p
      obtain ⟨i', u'⟩ := q
      have ha := congrArg (fun z : TreeColouring τ m g => z.1.1) e
      have hu := congrArg (fun z : TreeColouring τ m g => z.1.2) e
      obtain rfl : i = i' := Subtype.ext (Prod.ext ha (funext fun j => Fin.ext (by
        rw [← hY i u j, ← hY i' u' j]
        exact congrArg (fun T : ColourTree => T.leafColour j) hu)))
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hu))
    · have hlt : ∀ j : Fin g, y.1.2.leafColour j < 2 * m - 1 + 1 := fun j => by
        have := y.leaf_spec j
        have := (y.1.1 j).isLt
        omega
      refine ⟨⟨⟨(y.1.1, fun j => ⟨_, hlt j⟩), fun j => ?_⟩, ⟨y.1.2, ?_⟩⟩, rfl⟩
      · have := y.2.2 j j.isLt
        rwa [loopsExt, dif_pos j.isLt] at this
      · obtain ⟨h1, h2, h3, -⟩ := Bracketing.mem_colourings.1 y.2.1
        refine Bracketing.mem_colourings.2 ⟨h1, h2, h3, fun t ht => ?_⟩
        simp [s, hτ ▸ ht]
  -- the change in each block
  choose M N hMO hMN hNM hMv hNv using fun i : κ =>
    exists_treeChange hm hord hδ hδO hO hδ0 (c i) (s i) (hcs i) τ hτ
  obtain ⟨f, hf, hspan⟩ := GilmerMasbaum.exists_basis_of_blocks O (X := X) (Y := Y)
    (b.reindex (Equiv.ofBijective EX hEX).symm) M N
    (fun i T x => (hMO i T x).1) (fun i x T => (hMO i T x).2) hMN hNM
  refine ⟨f.reindex (Equiv.ofBijective EY hEY), fun y => ?_, ?_⟩
  · obtain ⟨⟨i, T⟩, rfl⟩ := hEY.2 y
    rw [Basis.reindex_apply, show (Equiv.ofBijective EY hEY).symm (EY ⟨i, T⟩) = ⟨i, T⟩ from
        (Equiv.ofBijective EY hEY).symm_apply_apply _, hf,
      treeGraphVector, show (EY ⟨i, T⟩).halfLoops = c i from funext fun j => Fin.ext
        (show T.1.leafColour j / 2 = (i.1.2 j : ℕ) / 2 by rw [hY]), hMv i T, map_sum,
      Finset.smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply, hb, graphVector, hhalve,
      map_smul, smul_comm]
    simp only [LollipopPath.exponent, LollipopPath.stickLevel, TreeColouring.exponent, EX, EY, hY]
  · rw [Basis.range_reindex, hspan, Basis.range_reindex]

end Canon.BHMVPlanar

end
