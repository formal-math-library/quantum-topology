/-
The bounded cocycle of a triangulated piece with given turns on the frontier.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFrame
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.FrontierCocycle

/-!
# Cocycles of triangulated pieces

A triangulated piece has a frame in which the frontier is the space of a sublist.  Turns of size
one on the faces in the frontier that are those of a map to the circle, up to a lift, are the values
of a bounded integral cocycle of the piece.

## Main results

* `LowDimensionalTopology.Tower.IsBandTriangulation.exists_bandCocycle`: the bounded cocycle.

This file contains auxiliary lemmas only.
-/

open Set Diagram
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (mem_tetrahedraSpace)
open LowDimensionalTopology.ListedGroup (SameMember tetrahedraSpace_subset)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The cocycle of a triangulated piece** with turns on the frontier that are those of a map. -/
theorem IsBandTriangulation.exists_bandCocycle {B : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {d : ℕ × List (List ℕ)} {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hP : IsBandTriangulation B X d P) (hX : IsCompact X) (hconn : IsConnected X)
    (hman : TopManifold.IsTopologicalManifold 3 X) (F : C(X, Circle))
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη : ContinuousOn η (frontier X))
    {b : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ}
    (hb : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
      ∀ i j, u i ≠ 0 → u j ≠ 0 → |b i j| ≤ 1)
    (hcoc : ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
      ∀ i j k, u i ≠ 0 → u j ≠ 0 → u k ≠ 0 → b i j + b j k = b i k)
    (hF : ∀ u ∈ tetrahedraSpace d, ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = P u →
      P u ∈ frontier X → ∀ o, u o ≠ 0 →
        F x = Circle.exp (2 * Real.pi * (∑ v, u v * (b o v : ℝ) + η x))) :
    ∃ z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ,
      (∀ u v, |z u v| ≤ iteratedExp 11 (B + 10)) ∧
      (∀ l ∈ d.2, ∀ u v w : Fin (d.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
        z u v + z v w = z u w) ∧
      ∀ u ∈ tetrahedraSpace d, P u ∈ frontier X →
        ∀ i j, u i ≠ 0 → u j ≠ 0 → z i j = b i j := by
  classical
  obtain ⟨L, e, -, hL, hsp, he, hfr⟩ := hP.exists_frame
  have hsub : ∀ m ∈ L, ∃ M ∈ d.2 ++ L, m ⊆ M := fun m hm =>
    ⟨m, List.mem_append_right _ hm, List.Subset.refl m⟩
  -- the points of the sublist lie over the frontier
  have hLd : ∀ {u : Fin (d.1 + 1) → ℝ}, u ∈ tetrahedraSpace (d.1, L) →
      u ∈ tetrahedraSpace d ∧ P u ∈ frontier X := fun {u} hu => by
    obtain ⟨m, hm, hu1, hu0⟩ := mem_tetrahedraSpace.1 hu
    have hc : u ∈ tetrahedraSpace (d.1, d.2 ++ L) :=
      mem_tetrahedraSpace.2 ⟨m, List.mem_append_right _ hm, hu1, hu0⟩
    have := (hfr ⟨u, hc⟩).2 hu
    rw [he] at this
    exact ⟨hsp.subset hc, this⟩
  have hdL : ∀ {u}, u ∈ tetrahedraSpace d → P u ∈ frontier X →
      ∀ i j, u i ≠ 0 → u j ≠ 0 → SameMember (d.1, L) i j := fun {u} hu hf i j hi hj => by
    have := (hfr ⟨u, hsp.superset hu⟩).1 (by rw [he]; exact hf)
    obtain ⟨m, hm, -, hu0⟩ := mem_tetrahedraSpace.1 this
    exact ⟨Nat.le_of_lt_succ i.2, Nat.le_of_lt_succ j.2, m, hm, by_contra fun h => hi (hu0 i h),
      by_contra fun h => hj (hu0 j h)⟩
  -- three labels of a member are seen at one point
  have hwit : ∀ m ∈ L, ∀ i j k : Fin (d.1 + 1), (i : ℕ) ∈ m → (j : ℕ) ∈ m → (k : ℕ) ∈ m →
      ∃ u ∈ tetrahedraSpace d, P u ∈ frontier X ∧ u i ≠ 0 ∧ u j ≠ 0 ∧ u k ≠ 0 :=
    fun m hm i j k hi hj hk => by
      let u : Fin (d.1 + 1) → ℝ := fun v =>
        ((if v = i then 1 else 0) + (if v = j then 1 else 0) + if v = k then 1 else 0) / 3
      have h0 : ∀ v, 0 ≤ u v := fun v => by simp only [u]; positivity
      have hu : u ∈ tetrahedraSpace (d.1, L) := mem_tetrahedraSpace.2 ⟨m, hm, ⟨h0, by
        simp only [u, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        norm_num⟩, fun v hv => by
        have hne : ∀ w : Fin (d.1 + 1), (w : ℕ) ∈ m → v ≠ w := fun w hw h => hv (h ▸ hw)
        simp [u, hne i hi, hne j hj, hne k hk]⟩
      refine ⟨u, (hLd hu).1, (hLd hu).2, ?_, ?_, ?_⟩ <;>
        · simp only [u, if_true]
          positivity
  let b₀ : ℕ → ℕ → ℤ := fun x y =>
    if h : x < d.1 + 1 ∧ y < d.1 + 1 then b ⟨x, h.1⟩ ⟨y, h.2⟩ else 0
  have hb₀ : IsListCocycle (d.1, L) b₀ := fun m hm x hx y hy w hw h1 h2 h3 => by
    replace h1 := Nat.lt_succ_of_le h1
    replace h2 := Nat.lt_succ_of_le h2
    replace h3 := Nat.lt_succ_of_le h3
    obtain ⟨u, hu, hf, hi, hj, hk⟩ := hwit m hm ⟨x, h1⟩ ⟨y, h2⟩ ⟨w, h3⟩ hx hy hw
    simp only [b₀, dif_pos (And.intro h1 h2), dif_pos (And.intro h2 h3),
      dif_pos (And.intro h1 h3)]
    exact hcoc u hu hf _ _ _ hi hj hk
  have hb₀M : ∀ x y, SameMember (d.1, L) x y → (b₀ x y).natAbs ≤ 1 :=
    fun x y ⟨h1, h2, m, hm, hx, hy⟩ => by
      obtain ⟨u, hu, hf, hi, hj, -⟩ := hwit m hm ⟨x, Nat.lt_succ_of_le h1⟩
        ⟨y, Nat.lt_succ_of_le h2⟩ ⟨x, Nat.lt_succ_of_le h1⟩ hx hy hx
      have := hb u hu hf _ _ hi hj
      simp only [b₀, dif_pos (And.intro (Nat.lt_succ_of_le h1) (Nat.lt_succ_of_le h2))]
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
  obtain ⟨Gb, hGb⟩ := exists_affine_circleMap hb₀
  let θ : C(tetrahedraSpace (d.1, L), ℝ) := ⟨fun u => 2 * Real.pi * η (P u.1),
    continuous_const.mul (hη.comp_continuous
      (P.continuous_of_finiteDimensional.comp continuous_subtype_val) fun u => (hLd u.2).2)⟩
  obtain ⟨z, hz, hzb, hzM⟩ := exists_bounded_cocycle_of_frontier (c := (d.1, d.2 ++ L)) hsub hX
    hconn hman e (fun u => (hfr u).1) hb₀ hb₀M hGb (F.comp ⟨e, e.continuous⟩) θ fun u => by
      obtain ⟨m, hm, hu1, hu0⟩ := mem_tetrahedraSpace.1 u.2
      obtain ⟨o, ho⟩ : ∃ o, u.1 o ≠ 0 := by
        by_contra! h
        simpa [h] using hu1.2
      rw [hGb m hm o (by_contra fun h => ho (hu0 o h)) u hu0, ← Circle.exp_add]
      have h := hF u.1 (hLd u.2).1 (e ⟨u.1, tetrahedraSpace_subset hsub u.2⟩) (he _)
        (hLd u.2).2 o ho
      refine h.trans (congrArg Circle.exp ?_)
      rw [he]
      simp [θ, b₀, mul_add, Fin.is_le]
  refine ⟨fun i j => z i j, fun i j => ?_, fun l hl i j k hi hj hk => ?_,
    fun u hu hf i j hi hj => ?_⟩
  · have h := (hzM i j).trans (frontierCocycle_le (k := 0) (x := B + 10) (M := 1) (by omega)
      (by simpa using hP.card_label_le.trans (Nat.le_add_right B 10)) (by simp))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  · exact hz l (List.mem_append_left _ hl) i hi j hj k hk (Nat.le_of_lt_succ i.2)
      (Nat.le_of_lt_succ j.2) (Nat.le_of_lt_succ k.2)
  · show z i j = b i j
    rw [hzb i j (hdL hu hf i j hi hj)]
    simp [b₀, Fin.is_le]

end LowDimensionalTopology.Tower
