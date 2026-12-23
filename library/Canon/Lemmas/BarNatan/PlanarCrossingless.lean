/-
Planar arc diagrams without holes are the crossingless pairings.
-/
import Canon.BarNatan.PlanarSmoothing
import Canon.Lemmas.BarNatan.PlanarEuler
import Canon.Lemmas.BarNatan.PlanarSubst
import Mathlib.Tactic.Linarith

/-!
# Planar arc diagrams without holes

An arc diagram without holes is a pairing of the marked points of the outer circle, and it is
planar exactly when its arcs do not cross.  Both directions go through the description of
planarity by flows and potentials: a flow along the arcs is the difference of a potential on the
faces.

## Main statements

* `BarNatan.Smoothing.toArcDiagram_isDrawable`: a smoothing is a planar arc diagram.
* `BarNatan.ArcDiagram.IsDrawable.isCrossingless_outerPair`: the arcs of a planar arc diagram
  without holes do not cross.
* `BarNatan.ArcDiagram.IsDrawable.smoothing_pair`: placing smoothings into the holes of a planar arc
  diagram gives a crossingless curve, so that the arcs of `D.smoothing O` are the composed arcs.
-/

namespace BarNatan

open Finset

variable {k : ℕ}

/-- The sum of a function over an initial segment of `Fin k` drops by the value at the end of the
segment when that end is turned back by one step, if the sum over all of `Fin k` vanishes. -/
theorem sum_Iic_finRotate_symm (f : Fin k → ℚ) (hf : ∑ q, f q = 0) (q : Fin k) :
    ∑ j ∈ Iic ((finRotate k).symm q), f j = ∑ j ∈ Iic q, f j - f q := by
  obtain ⟨r, rfl⟩ := (finRotate k).surjective q
  rw [Equiv.symm_apply_apply]
  cases k with
  | zero => exact r.elim0
  | succ n =>
    rcases eq_or_ne r (Fin.last n) with rfl | hr
    · rw [finRotate_last]
      have h1 : Iic (Fin.last n) = univ := by rw [← Fin.top_eq_last, Iic_top]
      have h2 : Iic (0 : Fin (n + 1)) = {0} := by
        ext j
        simp
      rw [h1, h2, hf, sum_singleton, sub_self]
    · have hv : ((finRotate (n + 1) r : Fin (n + 1)) : ℕ) = r + 1 := coe_finRotate_of_ne_last hr
      have h1 : Iic (finRotate (n + 1) r) = insert (finRotate (n + 1) r) (Iic r) := by
        ext j
        simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, hv]
        omega
      have h2 : finRotate (n + 1) r ∉ Iic r := by
        simp only [mem_Iic, Fin.le_def, hv]
        omega
      rw [h1, sum_insert h2]
      ring

/-- For a crossingless involution `p` of `Fin k`, the open interval between the two ends `i` and
`p i` of an arc is mapped into itself by `p`. -/
theorem IsCrossingless.apply_mem_Ioo {p : Fin k → Fin k} (hp : IsCrossingless p)
    (hpp : ∀ i, p (p i) = i) {i j : Fin k} (hj : j ∈ Ioo i (p i)) : p j ∈ Ioo i (p i) := by
  rw [mem_Ioo] at hj ⊢
  refine ⟨?_, hp i j hj.1 hj.2⟩
  by_contra h
  have h2 : p j ≠ i := by
    intro e
    have h3 := congrArg p e
    rw [hpp] at h3
    rw [h3] at hj
    exact lt_irrefl _ hj.2
  have h4 := hp (p j) i (lt_of_le_of_ne (not_lt.1 h) h2) (by rw [hpp]; exact hj.1)
  rw [hpp] at h4
  exact lt_asymm h4 hj.2

/-- For a crossingless fixed-point-free involution `p` of `Fin k` and a function `f` that changes
sign under `p`, the sums of `f` over the initial segments ending at the two ends of an arc differ
by the value of `f` at the end: the points strictly between the two ends cancel in pairs. -/
theorem IsCrossingless.sum_Iic_sub_sum_Iic {p : Fin k → Fin k} (hp : IsCrossingless p)
    (hpp : ∀ i, p (p i) = i) (hne : ∀ i, p i ≠ i) (f : Fin k → ℚ) (hf : ∀ q, f (p q) = -f q)
    (q : Fin k) : ∑ j ∈ Iic q, f j - ∑ j ∈ Iic (p q), f j = f q := by
  have key : ∀ i : Fin k, i < p i → ∑ j ∈ Iic (p i), f j = ∑ j ∈ Iic i, f j + f (p i) := by
    intro i hi
    have h0 : ∑ j ∈ Ioo i (p i), f j = 0 := by
      refine sum_involution (fun j _ => p j) (fun j _ => ?_) (fun j _ _ => hne j)
        (fun j hj => hp.apply_mem_Ioo hpp hj) (fun j _ => hpp j)
      rw [hf, add_neg_cancel]
    have h1 : Disjoint (Iic i) (Ioc i (p i)) := by
      rw [disjoint_left]
      intro j hj hj'
      exact absurd (mem_Iic.1 hj) (not_le.2 (mem_Ioc.1 hj').1)
    rw [← Iic_union_Ioc_eq_Iic hi.le, sum_union h1, ← Ioo_insert_right hi,
      sum_insert right_notMem_Ioo, h0, add_zero]
  rcases lt_or_gt_of_ne (hne q) with h | h
  · have h1 := key (p q) (by rw [hpp]; exact h)
    rw [hpp] at h1
    rw [h1]
    ring
  · rw [key q h, hf]
    ring

/-- A smoothing, seen as an arc diagram without holes, is planar. -/
theorem Smoothing.toArcDiagram_isDrawable (O : Smoothing k) : O.toArcDiagram.IsDrawable := by
  refine ArcDiagram.isDrawable_of_forall_exists_potential fun z hz hout _ => ?_
  set f : Fin k → ℚ := fun q => (z (Sum.inl q) : ℚ) with hf
  have hfp : ∀ q, f (O.pair q) = -f q := by
    intro q
    have h2 : z (Sum.inl (O.pair q)) = -z (Sum.inl q) := hz (Sum.inl q)
    simp only [hf, h2, Int.cast_neg]
  have hsum : ∑ q, f q = 0 := by
    simp only [hf]
    exact_mod_cast hout
  have hco := O.noncrossing.sum_Iic_sub_sum_Iic O.pair_pair O.pair_ne f hfp
  refine ⟨Sum.elim (fun q => ∑ j ∈ Iic q, f j) fun y => y.1.elim0, ?_, ?_⟩
  · rintro (q | ⟨i, _⟩)
    · show ∑ j ∈ Iic ((finRotate k).symm (O.pair q)), f j = ∑ j ∈ Iic q, f j
      rw [sum_Iic_finRotate_symm f hsum, hfp]
      linarith [hco q]
    · exact i.elim0
  · rintro (q | ⟨i, _⟩)
    · exact (hco q).symm
    · exact i.elim0

/-- If a function on `Fin k` changes by `ζ q` when `q` is turned back by one step, and `ζ`
vanishes at all points after `l` up to `r`, then the function takes the same value at `l` and
`r`. -/
theorem eq_of_finRotate_symm_step {γ ζ : Fin k → ℚ}
    (hstep : ∀ q, γ ((finRotate k).symm q) = γ q - ζ q) {l r : Fin k} (hlr : l ≤ r)
    (h0 : ∀ m, l < m → m ≤ r → ζ m = 0) : γ r = γ l := by
  have := l.neZero
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (r : ℕ) = l + d := ⟨r - l, by have := Fin.le_def.1 hlr; omega⟩
  clear hlr
  induction d generalizing r with
  | zero => rw [Fin.ext (by omega : (r : ℕ) = l)]
  | succ d ih =>
    have hr0 : r ≠ 0 := by
      intro e
      rw [e] at hd
      simp at hd
    have hv : (((finRotate k).symm r : Fin k) : ℕ) = r - 1 := coe_finRotate_symm_of_ne_zero hr0
    have h1 : γ ((finRotate k).symm r) = γ r := by
      rw [hstep, h0 r (Fin.lt_def.2 (by omega)) le_rfl, sub_zero]
    rw [← h1]
    refine ih (fun m hm hm' => h0 m hm ?_) (by omega)
    rw [Fin.le_def] at hm' ⊢
    omega

/-- A planar arc diagram without holes is crossingless: its arcs, as a pairing of the marked
points of the outer circle, do not cross. -/
theorem ArcDiagram.IsDrawable.isCrossingless_outerPair {ι : Type} [Fintype ι] [DecidableEq ι]
    {ks : ι → ℕ} [IsEmpty ι] {D : ArcDiagram ι ks k} (h : D.IsDrawable) :
    IsCrossingless D.outerPair := by
  intro i j hij hj
  by_contra hcon
  have hpp : ∀ q, D.outerPair (D.outerPair q) = q := D.outerPair_outerPair
  have hne : ∀ q, D.outerPair q ≠ q := D.outerPair_ne
  have hpij : D.outerPair i < D.outerPair j := by
    refine lt_of_le_of_ne (not_lt.1 hcon) fun e => ?_
    have h1 := congrArg D.outerPair e
    rw [hpp, hpp] at h1
    exact hij.ne h1
  -- the flow that sends one unit along the arc from `i`
  set ζ : Fin k → ℚ := fun q => if q = i then 1 else if q = D.outerPair i then -1 else 0 with hζ
  have hζp : ∀ q, ζ (D.outerPair q) = -ζ q := by
    intro q
    simp only [hζ]
    by_cases h1 : q = i
    · rw [h1, if_neg (hne i), if_pos rfl, if_pos rfl]
    · by_cases h2 : q = D.outerPair i
      · rw [h2, hpp, if_pos rfl, if_neg (hne i), if_pos rfl, neg_neg]
      · have h3 : D.outerPair q ≠ i := fun e => h2 (by rw [← e, hpp])
        have h4 : D.outerPair q ≠ D.outerPair i := fun e => h1 (by
          have h5 := congrArg D.outerPair e
          rwa [hpp, hpp] at h5)
        rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2, neg_zero]
  have hz : ∀ x, (Sum.elim ζ fun y => isEmptyElim y.1 : ArcEnd ι ks k → ℚ) (D.pair x) =
      -(Sum.elim ζ fun y => isEmptyElim y.1 : ArcEnd ι ks k → ℚ) x := by
    rintro (q | y)
    · rw [← D.inl_outerPair]
      exact hζp q
    · exact isEmptyElim y.1
  have hout : ∑ q : Fin k, (Sum.elim ζ fun y => isEmptyElim y.1 : ArcEnd ι ks k → ℚ) (Sum.inl q)
      = 0 := by
    have h1 : ∀ q, ζ q = (if q = i then (1 : ℚ) else 0) +
        (if q = D.outerPair i then (-1 : ℚ) else 0) := by
      intro q
      simp only [hζ]
      by_cases h1 : q = i
      · rw [h1, if_pos rfl, if_pos rfl, if_neg (hne i).symm, add_zero]
      · rw [if_neg h1, if_neg h1, zero_add]
    simp only [Sum.elim_inl]
    simp_rw [h1, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    norm_num
  obtain ⟨g, hg1, hg2⟩ := h.exists_potential _ hz hout fun i' => isEmptyElim i'
  have hco : ∀ q, ζ q = g (Sum.inl q) - g (Sum.inl (D.outerPair q)) := by
    intro q
    rw [D.inl_outerPair]
    exact hg2 (Sum.inl q)
  have hstep : ∀ q, g (Sum.inl ((finRotate k).symm q)) = g (Sum.inl q) - ζ q := by
    intro q
    have h1 := hg1 (D.pair (Sum.inl q))
    rw [D.pair_pair, ← D.inl_outerPair] at h1
    have h3 : rotPerm ι ks k (Sum.inl q) = Sum.inl ((finRotate k).symm q) := rfl
    rw [← h3, h1, hco q]
    ring
  have hζ0 : ∀ m, m ≠ i → m ≠ D.outerPair i → ζ m = 0 := by
    intro m h1 h2
    simp only [hζ]
    rw [if_neg h1, if_neg h2]
  have e1 : g (Sum.inl j) = g (Sum.inl i) :=
    eq_of_finRotate_symm_step (γ := fun q => g (Sum.inl q)) hstep hij.le fun m hm hm' =>
      hζ0 m hm.ne' (lt_of_le_of_lt hm' hj).ne
  have e2 : g (Sum.inl (D.outerPair j)) = g (Sum.inl (D.outerPair i)) :=
    eq_of_finRotate_symm_step (γ := fun q => g (Sum.inl q)) hstep hpij.le fun m hm hm' =>
      hζ0 m ((hij.trans hj).trans hm).ne' hm.ne'
  have e3 := hco i
  have e4 := hco j
  rw [hζ0 j hij.ne' hj.ne] at e4
  have e5 : ζ i = 1 := if_pos rfl
  rw [e5] at e3
  rw [e1, e2] at e4
  linarith

/-- In a planar arc diagram the curve obtained by placing smoothings into the holes is
crossingless, so that the arcs of the smoothing `D.smoothing O` are the composed arcs. -/
theorem ArcDiagram.IsDrawable.smoothing_pair {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    {D : ArcDiagram ι ks k} (hD : D.IsDrawable) (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    (D.smoothing O).pair q = D.smoothingPair O q := by
  have : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  have h : IsCrossingless (D.smoothingPair O) :=
    (hD.subst fun i => (O i).toArcDiagram_isDrawable).isCrossingless_outerPair
  exact if_pos h

end BarNatan
