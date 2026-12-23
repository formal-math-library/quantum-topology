/-
The cable of a wiring diagram: every arc replaced by parallel arcs.
-/
import Canon.Lemmas.BarNatan.PlanarEuler
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cables of wiring diagrams

In the cable with `m` strands of a wiring diagram every marked point becomes `m` neighbouring
marked points on its circle, at the positions `0, …, m - 1` along the rotation of the circle, and
every arc becomes `m` parallel arcs, so that the position `p` at one end of an arc is joined to
the position `m - 1 - p` at the other end.

## Main definitions and results

* `BarNatan.ArcDiagram.cableEnd`: the marked points of the cable.
* `BarNatan.ArcDiagram.cable`: the cable.
* `BarNatan.ArcDiagram.isDrawable_cable`: the cable of a planar diagram is planar.
-/

namespace BarNatan

namespace ArcDiagram

variable {ι : Type} {ks ks' : ι → ℕ} {k : ℕ} (m : ℕ) (h : ∀ i, ks' i = ks i * m)

/-- The marked point at the position `p` among the `m` points that replace the marked point `x`:
positions grow along the rotation, so counterclockwise on the holes and clockwise on the outer
circle, while the numbering of both circles grows counterclockwise. -/
def cableEnd : ArcEnd ι ks k × Fin m ≃ ArcEnd ι ks' (k * m) :=
  (Equiv.sumProdDistrib _ _ _).trans <| Equiv.sumCongr
    (((Equiv.refl _).prodCongr Fin.revPerm).trans finProdFinEquiv)
    ((Equiv.sigmaProdDistrib _ _).trans
      (Equiv.sigmaCongrRight fun i => finProdFinEquiv.trans (finCongr (h i).symm)))

/-- **The cable with `m` strands**: every arc becomes `m` parallel arcs and every closed arc `m`
closed arcs. -/
def cable (D : ArcDiagram ι ks k) : ArcDiagram ι ks' (k * m) where
  pair y := cableEnd m h (D.pair ((cableEnd m h).symm y).1, ((cableEnd m h).symm y).2.rev)
  pair_pair y := by simp [D.pair_pair]
  pair_ne y := fun e => D.pair_ne _
    (congrArg Prod.fst ((cableEnd m h).eq_symm_apply.2 e))
  loops := m * D.loops

theorem cable_pair_cableEnd (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) (p : Fin m) :
    (D.cable m h).pair (cableEnd m h (x, p)) = cableEnd m h (D.pair x, p.rev) := by
  simp [cable]

theorem cableEnd_inr_val (i : ι) (j : Fin (ks i)) (p : Fin m) :
    cableEnd (k := k) m h (Sum.inr ⟨i, j⟩, p) =
      Sum.inr ⟨i, Fin.cast (h i).symm (finProdFinEquiv (j, p))⟩ := rfl

theorem cableEnd_inl_val (q : Fin k) (p : Fin m) :
    cableEnd (ks := ks) m h (Sum.inl q, p) = Sum.inl (finProdFinEquiv (q, p.rev)) := rfl

theorem finRotate_val {a : ℕ} (q : Fin a) :
    (finRotate a q : ℕ) = if (q : ℕ) + 1 = a then 0 else (q : ℕ) + 1 := by
  rcases a with - | a
  · exact q.elim0
  rw [coe_finRotate]
  simp [Fin.ext_iff]

variable {m}

theorem finRotate_finProdFinEquiv_succ {a : ℕ} (j : Fin a) (p p' : Fin m)
    (hp : (p' : ℕ) = p + 1) :
    finRotate (a * m) (finProdFinEquiv (j, p)) = finProdFinEquiv (j, p') := by
  refine Fin.ext ?_
  rw [finRotate_val]
  have h1 : m * (j + 1) ≤ a * m := by rw [Nat.mul_comm a]; exact Nat.mul_le_mul_left m j.isLt
  rw [Nat.mul_add, Nat.mul_one] at h1
  have := p'.isLt
  rw [if_neg (by simp [finProdFinEquiv]; omega)]
  simp [finProdFinEquiv]
  omega

theorem finRotate_finProdFinEquiv_last {a : ℕ} (j : Fin a) (p p' : Fin m)
    (hp : (p : ℕ) + 1 = m) (hp' : (p' : ℕ) = 0) :
    finRotate (a * m) (finProdFinEquiv (j, p)) = finProdFinEquiv (finRotate a j, p') := by
  refine Fin.ext ?_
  rw [finRotate_val]
  simp only [finProdFinEquiv_apply_val, finRotate_val, hp']
  have hj := j.isLt
  by_cases h : (j : ℕ) + 1 = a
  · have e : m * ((j : ℕ) + 1) = a * m := by rw [h, Nat.mul_comm]
    rw [Nat.mul_add, Nat.mul_one] at e
    rw [if_pos h, if_pos (by omega)]
    simp
  · have e : m * ((j : ℕ) + 1 + 1) ≤ a * m := by
      rw [Nat.mul_comm a]; exact Nat.mul_le_mul_left m (by omega)
    simp only [Nat.mul_add, Nat.mul_one] at e
    rw [if_neg h, if_neg (by omega), Nat.mul_add, Nat.mul_one]
    omega

theorem rotPerm_cableEnd_succ (x : ArcEnd ι ks k) (p p' : Fin m) (hp : (p' : ℕ) = p + 1) :
    rotPerm ι ks' (k * m) (cableEnd m h (x, p)) = cableEnd m h (x, p') := by
  rcases x with q | ⟨i, j⟩
  · refine congrArg Sum.inl ((Equiv.symm_apply_eq _).2 ?_)
    refine (finRotate_finProdFinEquiv_succ q p'.rev p.rev ?_).symm
    have := p'.isLt
    simp [Fin.val_rev]
    omega
  · refine congrArg Sum.inr (congrArg (Sigma.mk i) ?_)
    exact (cast_finRotate (h i).symm _).symm.trans
      (congrArg _ (finRotate_finProdFinEquiv_succ j p p' hp))

theorem rotPerm_cableEnd_last (x : ArcEnd ι ks k) (p p' : Fin m) (hp : (p : ℕ) + 1 = m)
    (hp' : (p' : ℕ) = 0) :
    rotPerm ι ks' (k * m) (cableEnd m h (x, p)) = cableEnd m h (rotPerm ι ks k x, p') := by
  rcases x with q | ⟨i, j⟩
  · refine congrArg Sum.inl ((Equiv.symm_apply_eq _).2 ?_)
    refine ((finRotate_finProdFinEquiv_last _ p'.rev p.rev ?_ ?_).trans ?_).symm
    · simp [Fin.val_rev]; omega
    · simp [Fin.val_rev]; omega
    · exact congrArg (fun j => finProdFinEquiv (j, p.rev))
        ((finRotate k).apply_symm_apply q)
  · refine congrArg Sum.inr (congrArg (Sigma.mk i) ?_)
    exact (cast_finRotate (h i).symm _).symm.trans
      (congrArg _ (finRotate_finProdFinEquiv_last j p p' hp hp'))

theorem sum_cableEnd_inl (z : ArcEnd ι ks' (k * m) → ℤ) :
    ∑ q : Fin k, ∑ p, z (cableEnd (ks := ks) m h (Sum.inl q, p)) = ∑ y, z (Sum.inl y) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun q _ => Equiv.sum_comp Fin.revPerm
    fun p => z (Sum.inl (finProdFinEquiv (q, p)))

theorem sum_cableEnd_inr (z : ArcEnd ι ks' (k * m) → ℤ) (i : ι) :
    ∑ j : Fin (ks i), ∑ p, z (cableEnd (k := k) m h (Sum.inr ⟨i, j⟩, p)) =
      ∑ y, z (Sum.inr ⟨i, y⟩) := by
  rw [← Equiv.sum_comp (finProdFinEquiv.trans (finCongr (h i).symm)), Fintype.sum_prod_type]
  rfl

/-- **The cable of a planar diagram is planar.**  A flow on the cable sums to one on the diagram,
whose potential is continued across each band. -/
theorem isDrawable_cable [Fintype ι] [DecidableEq ι] {D : ArcDiagram ι ks k} (hD : D.IsDrawable) :
    (D.cable m h).IsDrawable := by
  refine isDrawable_of_forall_exists_potential fun z hz hout hin => ?_
  let e := cableEnd (k := k) m h
  have hz' : ∀ x p, z (e (D.pair x, Fin.rev p)) = -z (e (x, p)) := fun x p => by
    have := hz (e (x, p))
    rwa [cable_pair_cableEnd] at this
  let z₀ : ArcEnd ι ks k → ℚ := fun x => ∑ p, (z (e (x, p)) : ℚ)
  have hz₀ : ∀ x, z₀ (D.pair x) = -z₀ x := fun x => by
    simp only [z₀, ← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun p _ => by
      rw [Fin.revPerm_apply, hz', Int.cast_neg]
  obtain ⟨g, hg, hg'⟩ := hD.exists_potential z₀ hz₀
    (by simp only [z₀, e]; exact_mod_cast (sum_cableEnd_inl h z).trans hout)
    fun i => by simp only [z₀, e]; exact_mod_cast (sum_cableEnd_inr h z i).trans (hin i)
  let G : ArcEnd ι ks k × Fin m → ℚ := fun x =>
    g x.1 - ∑ l ∈ Finset.univ.filter (· < x.2), (z (e (x.1, l)) : ℚ)
  -- across the band the sums add up to the flow of the arc
  have hside : ∀ x p, G (D.pair x, Fin.rev p) = G (x, p) - z (e (x, p)) := fun x p => by
    have hsum : ∑ l ∈ Finset.univ.filter (· < p.rev), (z (e (D.pair x, l)) : ℚ) =
        -∑ l ∈ Finset.univ.filter (p < ·), (z (e (x, l)) : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_ (fun _ _ => Fin.rev_rev _)
        (fun _ _ => Fin.rev_rev _) fun l _ => ?_
      · simp [Fin.lt_rev_iff]
      · simp
      · rw [← Fin.rev_rev l, hz', Fin.rev_rev, Int.cast_neg]
    have hsplit : z₀ x = ∑ l ∈ Finset.univ.filter (· < p), (z (e (x, l)) : ℚ) + z (e (x, p)) +
        ∑ l ∈ Finset.univ.filter (p < ·), (z (e (x, l)) : ℚ) := by
      simp only [z₀]
      rw [← Finset.sum_filter_add_sum_filter_not _ (· < p), add_assoc]
      congr 1
      rw [Finset.filter_congr (q := fun l => l = p ∨ p < l) (fun l _ => by
          rw [not_lt, le_iff_eq_or_lt, eq_comm]),
        Finset.filter_or, Finset.sum_union
          (Finset.disjoint_filter.2 fun l _ hl hl' => hl'.ne hl.symm)]
      simp [Finset.filter_eq']
    have := hg' x
    simp only [G, hsum]
    linarith
  refine ⟨fun y => G (e.symm y), fun y => ?_, fun y => ?_⟩
  · obtain ⟨⟨x, p⟩, rfl⟩ := e.surjective y
    simp only [e, cable_pair_cableEnd, Equiv.symm_apply_apply]
    rcases Nat.eq_zero_or_pos (p : ℕ) with hp | hp
    · rw [rotPerm_cableEnd_last h (D.pair x) p.rev p (by simp [Fin.val_rev]; omega) hp,
        Equiv.symm_apply_apply]
      have : Finset.univ.filter (· < p) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun l _ hl => by rw [Fin.lt_def] at hl; omega
      simp [G, hg, this]
    · let p₀ : Fin m := ⟨p - 1, by omega⟩
      rw [rotPerm_cableEnd_succ h (D.pair x) p.rev p₀.rev
          (by simp [p₀, Fin.val_rev]; omega), Equiv.symm_apply_apply, hside]
      have : Finset.univ.filter (· < p) = insert p₀ (Finset.univ.filter (· < p₀)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
          Fin.ext_iff, p₀]
        omega
      simp [G, this]
      ring
  · obtain ⟨⟨x, p⟩, rfl⟩ := e.surjective y
    simp only [e, cable_pair_cableEnd, Equiv.symm_apply_apply, hside]
    ring

end ArcDiagram

end BarNatan
