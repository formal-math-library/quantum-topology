/-
The order of the pairs along the components of the link of a placed diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Placed
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The successor of a pair along the link

The upper arc at the basepoint of a pair of a placed diagram ends at the further point of a pair on
the same component.  This is a permutation of the pairs, and as the lower and upper arcs of a
cycle close up around the whole component, its cycles are the pairs of each component.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_successor`: the permutation.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link.LinkPointed.IsPlacedFor

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- A marked point is neither in the side nor off its closure. -/
theorem mark_mem_closure_sdiff (h : P.IsPlacedFor L comp U e) (x : P.D.Surface) :
    e x ∈ closure U ∧ e x ∉ U := by
  have hx : e x ∈ frontier U := h.range_eq.le (mem_range_self x)
  exact ⟨hx.1, fun hU => hx.2 (by rwa [(BP.isOpen_of_isSide h.isSide).interior_eq])⟩

/-- A component through the further point of a pair is that of the pair. -/
theorem comp_eq_of_apply_eq (h : P.IsPlacedFor L comp U e) {c : Fin r} {u : Circle} {j : Fin k}
    (hu : L.toCircle c u = e (P.z j)) : comp j = c := by
  obtain ⟨θ, hθ, -⟩ := h.crossesIn j
  by_contra hne
  exact disjoint_left.1 (L.pairwise_disjoint_range_toCircle hne) ⟨_, hθ⟩ ⟨u, hu⟩

/-- The basepoint of a pair is not the further point of one. -/
theorem w_ne_z (h : P.IsPlacedFor L comp U e) (i j : Fin k) : P.w i ≠ P.z j := by
  intro he
  obtain ⟨a, ha, hout⟩ := h.crossesOut i
  obtain ⟨b, hb, hin⟩ := h.crossesIn j
  rw [← he] at hb
  have hc : comp j = comp i := h.comp_eq_of_apply_eq (ha.trans (congrArg e he))
  rw [hc] at hb hin
  have hab := L.injective_toCircle _ (hb.trans ha.symm)
  obtain ⟨u, hu, hu'⟩ := (hin.and hout).exists
  rw [Circle.exp_add b u, hab, ← Circle.exp_add] at hu
  exact hu'.1 (subset_closure hu.1)

/-- **The successor of a pair along the link.**  It is a permutation with the upper arc at each
basepoint ending at the further point of the successor, and its cycles are the pairs of the
components. -/
theorem exists_successor (h : P.IsPlacedFor L comp U e) :
    ∃ π : Equiv.Perm (Fin k),
      (∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ L.toCircle (comp i) (Circle.exp θ') = e (P.z (π i)) ∧
        L.toCircle (comp i) (Circle.exp θ) = e (P.w i) ∧
        (∀ s ∈ Ioo θ θ', L.toCircle (comp i) (Circle.exp s) ∉ closure U) ∧
        BP.HasShadow (L.toCircle (comp i)) (Uᶜ ∩ offOthers L (comp i)) e
          (⋃ j, range (P.D.upper j)) θ θ') ∧
      (∀ i, comp (π i) = comp i) ∧ ∀ i j, comp j = comp i → π.SameCycle i j := by
  choose aU bU hU using h.upper_arc
  have hex : ∀ i, ∃ j, L.toCircle (comp i) (Circle.exp (bU i)) = e (P.z j) := fun i => by
    obtain ⟨-, ⟨x, ⟨j, rfl⟩, hj⟩, -⟩ := hU i
    exact ⟨j, hj.symm⟩
  choose succ hsucc using hex
  have hcomp : ∀ i, comp (succ i) = comp i := fun i => h.comp_eq_of_apply_eq (hsucc i)
  have hinj : Injective succ := by
    intro i j hij
    by_contra hne
    have hc : comp i = comp j := by rw [← hcomp i, hij, hcomp j]
    -- the shorter of the two arcs ends in the longer one
    have key : ∀ {i j : Fin k}, i ≠ j → comp i = comp j → succ i = succ j →
        bU j - aU j ≤ bU i - aU i → False := by
      intro i j hne hc hij hle
      obtain ⟨hlti, -, hwi, houti, -⟩ := hU i
      obtain ⟨hltj, -, hwj, -, -⟩ := hU j
      have hb : Circle.exp (bU i) = Circle.exp (bU j) := L.injective_toCircle (comp i)
        ((hsucc i).trans (by rw [hij, hc]; exact (hsucc j).symm))
      have hshift : L.toCircle (comp i) (Circle.exp (bU i - (bU j - aU j))) = e (P.w j) := by
        rw [Circle.exp_sub (bU i), hb, ← Circle.exp_sub, sub_sub_cancel, hc]
        exact hwj
      rcases hle.eq_or_lt with he | hlt
      · rw [he, sub_sub_cancel, hwi] at hshift
        exact hne (P.w_injective (h.isEmbedding.injective hshift))
      · exact houti _ ⟨by linarith, by linarith⟩ (hshift ▸ (h.mark_mem_closure_sdiff _).1)
    rcases le_total (bU j - aU j) (bU i - aU i) with hl | hl
    · exact key hne hc hij hl
    · exact key (Ne.symm hne) hc.symm hij.symm hl
  set π : Equiv.Perm (Fin k) := Equiv.ofBijective succ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨π, fun i => ?_, hcomp, fun i j hij => ?_⟩
  · obtain ⟨h1, -, h2, h3, h4⟩ := hU i
    exact ⟨aU i, bU i, h1, hsucc i, h2, h3, h4⟩
  -- the arcs of the cycle of `i`, laid one after the other
  choose aL bL hL using h.lower_arc
  have hcm : ∀ m : ℕ, comp ((π ^ m) i) = comp i := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hcomp _).trans ih
  set step : ℕ → ℝ := fun m =>
    (bL ((π ^ m) i) - aL ((π ^ m) i)) + (bU ((π ^ m) i) - aU ((π ^ m) i))
  set Θ : ℕ → ℝ := fun m => aL i + ∑ q ∈ Finset.range m, step q
  have hΘs : ∀ m, Θ (m + 1) = Θ m + step m := fun m => by
    simp only [Θ, Finset.sum_range_succ, add_assoc]
  have hmid : ∀ m, L.toCircle (comp i) (Circle.exp (Θ m)) = e (P.z ((π ^ m) i)) →
      L.toCircle (comp i) (Circle.exp (Θ m + (bL ((π ^ m) i) - aL ((π ^ m) i)))) =
        e (P.w ((π ^ m) i)) ∧
      Circle.exp (Θ m) = Circle.exp (aL ((π ^ m) i)) ∧
      Circle.exp (Θ m + (bL ((π ^ m) i) - aL ((π ^ m) i))) =
        Circle.exp (aU ((π ^ m) i)) := fun m hm => by
    obtain ⟨-, hz, hw, -⟩ := hL ((π ^ m) i)
    obtain ⟨-, -, hw', -⟩ := hU ((π ^ m) i)
    rw [hcm m] at hz hw hw'
    have h1 := L.injective_toCircle _ (hm.trans hz.symm)
    have h2 : Circle.exp (Θ m + (bL ((π ^ m) i) - aL ((π ^ m) i))) =
        Circle.exp (bL ((π ^ m) i)) := by
      rw [Circle.exp_add, h1, ← Circle.exp_add, add_sub_cancel]
    exact ⟨h2 ▸ hw, h1, h2.trans (L.injective_toCircle _ (hw.trans hw'.symm))⟩
  have hpt : ∀ m, L.toCircle (comp i) (Circle.exp (Θ m)) = e (P.z ((π ^ m) i)) := fun m => by
    induction m with
    | zero => simpa [Θ] using (hL i).2.1
    | succ m ih =>
      obtain ⟨-, -, h3⟩ := hmid m ih
      have hb := hsucc ((π ^ m) i)
      rw [hcm m] at hb
      rw [hΘs m, show Θ m + step m = Θ m + (bL ((π ^ m) i) - aL ((π ^ m) i)) +
        (bU ((π ^ m) i) - aU ((π ^ m) i)) from (add_assoc _ _ _).symm, Circle.exp_add, h3,
        ← Circle.exp_add, add_sub_cancel, hb, pow_succ']
      rfl
  -- the arcs go once round
  set N := orderOf π
  have hpos : ∀ m, 0 < step m := fun m =>
    add_pos (sub_pos.2 (hL _).1) (sub_pos.2 (hU _).1)
  have hround : aL i + 2 * Real.pi ≤ Θ N := by
    have hN : Circle.exp (Θ N) = Circle.exp (aL i) := L.injective_toCircle (comp i) <| by
      rw [hpt N, pow_orderOf_eq_one, Equiv.Perm.one_apply]
      exact (hL i).2.1.symm
    obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 hN
    have hlt : aL i < Θ N := lt_add_of_pos_right _
      (Finset.sum_pos (fun m _ => hpos m) (Finset.nonempty_range_iff.2 (orderOf_pos π).ne'))
    have h0 : (0 : ℝ) < q := by nlinarith [Real.pi_pos]
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (Int.cast_pos.1 h0 : 0 < q)
    nlinarith [Real.pi_pos]
  -- the further point of `j` is on one of them
  obtain ⟨t, hj, -⟩ := h.crossesIn j
  rw [hij] at hj
  set s := toIcoMod Real.two_pi_pos (aL i) t
  obtain ⟨hs0, hs1⟩ := toIcoMod_mem_Ico Real.two_pi_pos (aL i) t
  have hs : L.toCircle (comp i) (Circle.exp s) = e (P.z j) := by
    rw [show Circle.exp s = Circle.exp t from Circle.exp_eq_exp.2
      ⟨-toIcoDiv Real.two_pi_pos (aL i) t, by
        have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (aL i) t
        rw [zsmul_eq_mul] at this
        push_cast
        linarith⟩, hj]
  obtain ⟨m, hlo, hhi⟩ : ∃ m, Θ m ≤ s ∧ s < Θ (m + 1) := by
    have hex : ∃ m, s < Θ m := ⟨N, hs1.trans_le hround⟩
    have hne : Nat.find hex ≠ 0 := fun h0 => by
      have := h0 ▸ Nat.find_spec hex
      simp only [Θ, Finset.range_zero, Finset.sum_empty, add_zero] at this
      exact this.not_ge hs0
    refine ⟨Nat.find hex - 1, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hne)]
    exact Nat.find_spec hex
  rcases hlo.eq_or_lt with he | hlo
  · rw [← he, hpt m] at hs
    exact ⟨m, by simpa using h.z_injective (h.isEmbedding.injective hs)⟩
  obtain ⟨hw, h1, h3⟩ := hmid m (hpt m)
  set d := bL ((π ^ m) i) - aL ((π ^ m) i)
  rcases lt_trichotomy s (Θ m + d) with hlt | he | hgt
  · refine absurd ?_ (h.mark_mem_closure_sdiff (P.z j)).2
    have hmem := (hL ((π ^ m) i)).2.2.2.1 (aL ((π ^ m) i) + (s - Θ m))
      ⟨by linarith, by simp only [d] at hlt; linarith⟩
    rwa [hcm m, Circle.exp_add, ← h1, ← Circle.exp_add, add_sub_cancel, hs] at hmem
  · rw [he, hw] at hs
    exact absurd (h.isEmbedding.injective hs) (h.w_ne_z _ _)
  · refine absurd (h.mark_mem_closure_sdiff (P.z j)).1 ?_
    have hnot := (hU ((π ^ m) i)).2.2.2.1 (aU ((π ^ m) i) + (s - (Θ m + d)))
      ⟨by linarith, by rw [hΘs m] at hhi; simp only [step] at hhi; linarith⟩
    rwa [hcm m, Circle.exp_add, ← h3, ← Circle.exp_add, add_sub_cancel, hs] at hnot

end FloerAnalysis.Link.LinkPointed.IsPlacedFor

end
