/-
A bounded cocycle of a class with given values on a sublist.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.ListClass
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Normalising a class

Let a non-zero multiple of a class have a bounded cocycle.  Rounding a potential of the difference
down makes the class itself bounded, and then a potential on a sublist, normalised in each part of
it, gives it any bounded values there that have the same sums along closed walks.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_potential`: potentials of bounded steps are bounded.
* `LowDimensionalTopology.Tower.exists_bounded_cocycle_extending`: the normalised cocycle.

This file contains auxiliary lemmas only.
-/

open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : ℕ × List (List ℕ)}

/-- Values that change by at most `D` along every member may be shifted on the parts of the list
to be bounded by the number of labels times `D`. -/
theorem exists_bounded_potential {g : ℕ → ℤ} {D : ℕ}
    (hg : ∀ u v, SameMember c u v → (g v - g u).natAbs ≤ D) :
    ∃ g' : ℕ → ℤ, (∀ u v, SameMember c u v → g' v - g' u = g v - g u) ∧
      ∀ v, (g' v).natAbs ≤ (c.1 + 1) * D := by
  classical
  let Gr : SimpleGraph (Fin (c.1 + 1)) := SimpleGraph.fromRel fun a b => SameMember c a b
  let base : ℕ → Fin (c.1 + 1) := fun v =>
    if hv : ∃ a, ∀ h : v < c.1 + 1, Gr.Reachable a ⟨v, h⟩ then Fin.find _ hv else 0
  have hreach : ∀ v (h : v < c.1 + 1), Gr.Reachable (base v) ⟨v, h⟩ := fun v h => by
    have hex : ∃ a, ∀ h : v < c.1 + 1, Gr.Reachable a ⟨v, h⟩ := ⟨⟨v, h⟩, fun _ => .rfl⟩
    simp only [base, dif_pos hex]
    exact Fin.find_spec hex h
  have hbase : ∀ {u v}, SameMember c u v → base u = base v := fun {u v} huv => by
    by_cases he : u = v
    · rw [he]
    have hu : u < c.1 + 1 := Nat.lt_succ_of_le huv.1
    have hv : v < c.1 + 1 := Nat.lt_succ_of_le huv.2.1
    have hadj : Gr.Reachable (⟨u, hu⟩ : Fin (c.1 + 1)) ⟨v, hv⟩ :=
      SimpleGraph.Adj.reachable (G := Gr) (by
        rw [SimpleGraph.fromRel_adj]
        exact ⟨fun e => he (Fin.mk.injEq .. ▸ e), Or.inl huv⟩)
    have hexu : ∃ a, ∀ h : u < c.1 + 1, Gr.Reachable a ⟨u, h⟩ := ⟨⟨u, hu⟩, fun _ => .rfl⟩
    have hexv : ∃ a, ∀ h : v < c.1 + 1, Gr.Reachable a ⟨v, h⟩ := ⟨⟨v, hv⟩, fun _ => .rfl⟩
    simp only [base, dif_pos hexu, dif_pos hexv]
    congr 1
    funext a
    exact propext ⟨fun h _ => (h hu).trans hadj, fun h _ => (h hv).trans hadj.symm⟩
  have hwalk : ∀ {a b : Fin (c.1 + 1)} (p : Gr.Walk a b),
      (g b - g a).natAbs ≤ p.length * D := fun {a b} p => by
    induction p with
    | nil => simp
    | @cons x y w hxy p ih =>
      have h1 : (g y - g x).natAbs ≤ D := by
        rw [SimpleGraph.fromRel_adj] at hxy
        rcases hxy.2 with h | h
        · exact hg _ _ h
        · have := hg _ _ h
          omega
      rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
      omega
  refine ⟨fun v => if SameMember c v v then g v - g (base v : ℕ) else 0, fun u v huv => ?_,
    fun v => ?_⟩
  · simp only [if_pos huv.left, if_pos huv.right, hbase huv]
    ring
  · show (if _ then _ else _ : ℤ).natAbs ≤ _
    split_ifs with hv
    · obtain ⟨p, hp⟩ := (hreach v (Nat.lt_succ_of_le hv.1)).exists_isPath
      refine (hwalk p).trans (Nat.mul_le_mul_right D ?_)
      have := hp.length_lt
      rw [Fintype.card_fin] at this
      omega
    · simp

/-- **A bounded cocycle with given values on a sublist.**  `z` is a bounded cocycle of `k` times the
class of `z₀`, and `b` sums as `z₀` along the closed walks of the sublist. -/
theorem exists_bounded_cocycle_extending {L : List (List ℕ)} (hsub : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M)
    {z z₀ b : ℕ → ℕ → ℤ} {k : ℤ} {M : ℕ} (hk : k ≠ 0) (hz : IsListCocycle c z)
    (hz₀ : IsListCocycle c z₀) (hb : IsListCocycle (c.1, L) b)
    (hzM : ∀ u v, (z u v).natAbs ≤ M)
    (hbM : ∀ u v, SameMember (c.1, L) u v → (b u v).natAbs ≤ M)
    (hclass : ∀ u l, isWalk c u u l → cocycleWalkSum z l = k * cocycleWalkSum z₀ l)
    (hbclass : ∀ u l, isWalk (c.1, L) u u l → cocycleWalkSum b l = cocycleWalkSum z₀ l) :
    ∃ z₁, IsListCocycle c z₁ ∧ (∀ u v, SameMember (c.1, L) u v → z₁ u v = b u v) ∧
      (∀ u l, isWalk c u u l → cocycleWalkSum z₁ l = cocycleWalkSum z₀ l) ∧
      ∀ u v, (z₁ u v).natAbs ≤ 5 * (c.1 + 2) * (M + 1) := by
  classical
  have hdiff : IsListCocycle c fun u v => 1 * z u v + -k * z₀ u v :=
    fun m hm x hx y hy w hw h1 h2 h3 => by
      linear_combination hz m hm x hx y hy w hw h1 h2 h3 -
        k * hz₀ m hm x hx y hy w hw h1 h2 h3
  obtain ⟨f, hf⟩ := exists_potential (c := c) (L := c.2)
    (fun m hm => ⟨m, hm, List.Subset.refl m⟩) hdiff fun u l hl => by
      rw [walkSum_linear, hclass u l hl]
      ring
  -- the class itself, bounded
  set z' : ℕ → ℕ → ℤ := fun u v => z₀ u v + f v / k - f u / k with hz'_def
  have hz'M : ∀ u v, SameMember c u v → (z' u v).natAbs ≤ M + 1 := fun u v huv => by
    have h1 := hf u v huv
    have hu := Int.emod_add_mul_ediv (f u) k
    have hv := Int.emod_add_mul_ediv (f v) k
    have hkz : k * z' u v = z u v + f u % k - f v % k := by
      simp only [hz'_def]
      linear_combination hv - hu - h1
    have hru : (f u % k).natAbs < k.natAbs ∧ 0 ≤ f u % k :=
      ⟨by have := Int.emod_lt_abs (f u) hk; have := Int.emod_nonneg (f u) hk
          rw [Int.abs_eq_natAbs] at *; omega,
        Int.emod_nonneg _ hk⟩
    have hrv : (f v % k).natAbs < k.natAbs ∧ 0 ≤ f v % k :=
      ⟨by have := Int.emod_lt_abs (f v) hk; have := Int.emod_nonneg (f v) hk
          rw [Int.abs_eq_natAbs] at *; omega,
        Int.emod_nonneg _ hk⟩
    have hle : k.natAbs * (z' u v).natAbs ≤ k.natAbs * (M + 1) := by
      rw [← Int.natAbs_mul, hkz]
      have h2 := hzM u v
      have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.2 hk
      have h3 : M ≤ k.natAbs * M := Nat.le_mul_of_pos_left M hk1
      rw [Nat.mul_succ]
      omega
    exact Nat.le_of_mul_le_mul_left hle (Int.natAbs_pos.2 hk)
  have hz' : IsListCocycle c z' := fun m hm x hx y hy w hw h1 h2 h3 => by
    simp only [hz'_def]
    linear_combination hz₀ m hm x hx y hy w hw h1 h2 h3
  have hz'class : ∀ u l, isWalk c u u l → cocycleWalkSum z' l = cocycleWalkSum z₀ l :=
      fun u l hl => by
    have h := walkSum_eq_sub (y := fun x y => 1 * z' x y + -1 * z₀ x y) (f := fun v => f v / k)
      (fun x y _ => by simp only [hz'_def]; ring) hl
    rw [walkSum_linear] at h
    linarith
  have hup : ∀ u v, SameMember (c.1, L) u v → SameMember c u v := fun u v ⟨h1, h2, m, hm, hu, hv⟩ =>
    let ⟨N, hN, hmN⟩ := hsub m hm
    ⟨h1, h2, N, hN, hmN hu, hmN hv⟩
  have hupw : ∀ u v l, isWalk (c.1, L) u v l → isWalk c u v l := fun u v l hl => by
    induction hl using walk_induction with
    | base h => exact isWalk_singleton.2 ⟨rfl, rfl, hup _ _ (isWalk_singleton.1 h).2.2⟩
    | step u x r _ hux _ ih => exact isWalk_cons_cons.2 ⟨rfl, hup _ _ hux, ih⟩
  -- the values on the sublist
  have hrest : IsListCocycle (c.1, L) fun u v => 1 * b u v + -1 * z' u v :=
    fun m hm x hx y hy w hw h1 h2 h3 => by
      obtain ⟨N, hN, hmN⟩ := hsub m hm
      linear_combination hb m hm x hx y hy w hw h1 h2 h3 -
        hz' N hN x (hmN hx) y (hmN hy) w (hmN hw) h1 h2 h3
  obtain ⟨g, hg⟩ := exists_potential (c := (c.1, L)) (L := L)
    (fun m hm => ⟨m, hm, List.Subset.refl m⟩) hrest fun u l hl => by
      rw [walkSum_linear, hbclass u l hl, hz'class u l (hupw u u l hl)]
      ring
  obtain ⟨g', hg', hg'M⟩ := exists_bounded_potential (c := (c.1, L)) (g := g) (D := 2 * M + 1)
    fun u v huv => by
      rw [← hg u v huv]
      have := hbM u v huv
      have := hz'M u v (hup u v huv)
      omega
  refine ⟨fun u v => if SameMember c u v then z' u v + g' v - g' u else 0,
    fun m hm x hx y hy w hw h1 h2 h3 => ?_, fun u v huv => ?_, fun u l hl => ?_, fun u v => ?_⟩
  · have hs : ∀ {p q : ℕ}, p ∈ m → q ∈ m → p ≤ c.1 → q ≤ c.1 → SameMember c p q :=
      fun hp hq hp' hq' => ⟨hp', hq', m, hm, hp, hq⟩
    simp only [if_pos (hs hx hy h1 h2), if_pos (hs hy hw h2 h3), if_pos (hs hx hw h1 h3)]
    linear_combination hz' m hm x hx y hy w hw h1 h2 h3
  · show (if _ then _ else _) = _
    rw [if_pos (hup u v huv)]
    linear_combination hg' u v huv - hg u v huv
  · have h := walkSum_eq_sub (c := c) (f := g') (y := fun x y =>
      1 * (if SameMember c x y then z' x y + g' y - g' x else 0) + -1 * z' x y)
      (fun x y hxy => by rw [if_pos hxy]; ring) hl
    rw [walkSum_linear, hz'class u l hl] at h
    linarith
  · show (if _ then _ else _ : ℤ).natAbs ≤ _
    split_ifs with huv
    · have h1 := hz'M u v huv
      have h2 : (g' u).natAbs ≤ (c.1 + 1) * (2 * M + 1) := hg'M u
      have h3 : (g' v).natAbs ≤ (c.1 + 1) * (2 * M + 1) := hg'M v
      have h4 : M + 1 + 2 * ((c.1 + 1) * (2 * M + 1)) ≤ 5 * (c.1 + 2) * (M + 1) := by nlinarith
      generalize (c.1 + 1) * (2 * M + 1) = Q at h2 h3 h4
      generalize 5 * (c.1 + 2) * (M + 1) = R at h4 ⊢
      have h5 := Int.natAbs_sub_le (z' u v + g' v) (g' u)
      have h6 := Int.natAbs_add_le (z' u v) (g' v)
      omega
    · simp

end LowDimensionalTopology.Tower
