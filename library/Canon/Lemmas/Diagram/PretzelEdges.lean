/-
The crossings and arcs of pretzel diagrams.
-/
import Canon.Diagram.Montesinos
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.TangleSumTwist
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The arcs of pretzel diagrams

The crossings of the pretzel diagram `P(q₀, …, qₙ)`, for non-zero `qᵢ`, are numbered by the band and
the height in it.  Each crossing is joined by two arcs to the next one above it, the top crossings
of neighbouring bands by an arc from top right to top left, the bottom ones likewise, and there is
no circle without crossings.

## Main results

* `Diagram.exists_band_equiv`: the arcs of a vertical band.
* `Diagram.exists_pretzel_equiv`: the arcs of the pretzel diagram.
-/

namespace Diagram

open Sum (inl inr)

section Sums

variable {S T : TangleB.PD 2 2}

/-- The arcs of a sum, read from the two cuts. -/
theorem edge_tangleSum_eq
    {b b' : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2}
    (h : detach (detach (Sum.map S.edge T.edge) (inl (inr endNE)) (inr (inr endNW)))
      (inl (inr endSE)) (inr (inr endSW)) (sumIncl _ _ b) = sumIncl _ _ b') :
    (tangleSum S T).edge b = b' :=
  pull_eq (sumProj_sumIncl _ _) h

variable {xS xS' xN xN' : Fin S.numCrossings × ZMod 4}
  {yS yS' yN yN' : Fin T.numCrossings × ZMod 4}
  (hS₀ : S.edge (inr endSW) = inl xS) (hS₁ : S.edge (inr endSE) = inl xS')
  (hS₂ : S.edge (inr endNW) = inl xN) (hS₃ : S.edge (inr endNE) = inl xN')
  (hT₀ : T.edge (inr endSW) = inl yS) (hT₁ : T.edge (inr endSE) = inl yS')
  (hT₂ : T.edge (inr endNW) = inl yN) (hT₃ : T.edge (inr endNE) = inl yN')
include hS₀ hS₁ hS₂ hS₃ hT₀ hT₁ hT₂ hT₃

/-- The arcs of a sum of two diagrams all whose ends go to crossings. -/
theorem edges_tangleSum :
    (tangleSum S T).edge (inr endSW) = inl (Fin.castAdd _ xS.1, xS.2) ∧
    (tangleSum S T).edge (inr endSE) = inl (Fin.natAdd _ yS'.1, yS'.2) ∧
    (tangleSum S T).edge (inr endNW) = inl (Fin.castAdd _ xN.1, xN.2) ∧
    (tangleSum S T).edge (inr endNE) = inl (Fin.natAdd _ yN'.1, yN'.2) ∧
    (tangleSum S T).edge (inl (Fin.castAdd _ xN'.1, xN'.2)) = inl (Fin.natAdd _ yN.1, yN.2) ∧
    (tangleSum S T).edge (inl (Fin.castAdd _ xS'.1, xS'.2)) = inl (Fin.natAdd _ yS.1, yS.2) ∧
    (∀ x y, S.edge (inl x) = inl y →
      (tangleSum S T).edge (inl (Fin.castAdd _ x.1, x.2)) = inl (Fin.castAdd _ y.1, y.2)) ∧
    (∀ x y, T.edge (inl x) = inl y →
      (tangleSum S T).edge (inl (Fin.natAdd _ x.1, x.2)) = inl (Fin.natAdd _ y.1, y.2)) ∧
    (tangleSum S T).loops = S.loops + T.loops := by
  have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have h : ∀ x, Sum.map S.edge T.edge x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
  have e₁ := S.edge_edge (inr endNE)
  have e₂ := S.edge_edge (inr endSE)
  have e₃ := T.edge_edge (inr endNW)
  have e₄ := T.edge_edge (inr endSW)
  rw [hS₃] at e₁
  rw [hS₁] at e₂
  rw [hT₂] at e₃
  rw [hT₀] at e₄
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
  any_goals
    refine edge_tangleSum_eq ?_
    rw [detach_eq_ite (detach_detach h2 _ _) (detach_ne h _ _) Sum.inl_ne_inr]
    simp [detach_eq_ite h2 h Sum.inl_ne_inr, sumIncl, Fin.natAdd, *]
  · intro hN
    rw [hN, e₂] at e₁
    simp at e₁
  · rw [if_neg (fun hh => by rw [hh, e₂] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₁] at hxy; simp at hxy)]
  · rw [if_neg (fun hh => by rw [hh, e₄] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₃] at hxy; simp at hxy)]
  · simp [tangleSum, hS₃]

omit hS₀ hS₁ hS₂ hS₃ hT₀ hT₁ hT₂ hT₃

end Sums

section Closure

variable {T : TangleB.PD 2 2} {xS xS' xN xN' : Fin T.numCrossings × ZMod 4}
  (hT₀ : T.edge (inr endSW) = inl xS) (hT₁ : T.edge (inr endSE) = inl xS')
  (hT₂ : T.edge (inr endNW) = inl xN) (hT₃ : T.edge (inr endNE) = inl xN')
include hT₀ hT₁ hT₂ hT₃

/-- The arcs of the numerator closure of a diagram all whose ends go to crossings. -/
theorem edges_numerator :
    (numerator T).edge xN = xN' ∧ (numerator T).edge xS = xS' ∧
    (∀ x y, T.edge (inl x) = inl y → (numerator T).edge x = y) ∧
    (numerator T).loops = T.loops := by
  have e₁ := T.edge_edge (inr endNW)
  have e₂ := T.edge_edge (inr endNE)
  have e₃ := T.edge_edge (inr endSW)
  have e₄ := T.edge_edge (inr endSE)
  rw [hT₂] at e₁
  rw [hT₃] at e₂
  rw [hT₀] at e₃
  rw [hT₁] at e₄
  refine ⟨?_, ?_, fun x y hxy => ?_, ?_⟩
  any_goals
    refine Sum.inl_injective (((numerator_eq_cutPairs T).1 _).symm.trans ?_)
    simp only [cutPairs]
    rw [detach_eq_ite (detach_detach T.edge_edge _ _) (detach_ne T.edge_ne _ _) (by simp)]
    simp [detach_eq_ite T.edge_edge T.edge_ne (show (inr endNW : _ ⊕ Fin 2 ⊕ Fin 2) ≠ inr endNE by
      simp), *]
  · rw [if_neg (fun hh => by rw [hh, e₃] at e₁; simp at e₁),
      if_neg (fun hh => by rw [hh, e₄] at e₁; simp at e₁)]
    rfl
  · rfl
  · rw [if_neg (fun hh => by rw [hh, e₃] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₄] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₁] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₂] at hxy; simp at hxy)]
    rfl
  · simp [numerator, closeUp, hT₂, detach_eq_ite T.edge_edge T.edge_ne
      (show (inr endNW : _ ⊕ Fin 2 ⊕ Fin 2) ≠ inr endNE by simp), hT₀, hT₃]

end Closure

/-- The arcs of a vertical band of `n + 1` crossings, numbered upwards. -/
theorem exists_band_equiv (pos : Bool) (n : ℕ) :
    ∃ e : Fin (n + 1) ≃ Fin ((vTwist pos)^[n + 1] inftyTangle).numCrossings,
      let T := (vTwist pos)^[n + 1] inftyTangle
      (∀ j, T.oddOver (e j) = pos) ∧ T.loops = 0 ∧
      (∀ j : Fin n, T.edge (inl (e j.castSucc, 0)) = inl (e j.succ, 1) ∧
        T.edge (inl (e j.castSucc, 3)) = inl (e j.succ, 2)) ∧
      T.edge (inr endSW) = inl (e 0, 1) ∧ T.edge (inr endSE) = inl (e 0, 2) ∧
      T.edge (inr endNW) = inl (e (Fin.last n), 0) ∧
      T.edge (inr endNE) = inl (e (Fin.last n), 3) := by
  induction n with
  | zero =>
    refine ⟨Equiv.refl _, ?_⟩
    cases pos <;>
      exact ⟨by decide, rfl, fun j => j.elim0, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply' (vTwist pos) (n + 1)]
    revert ih
    generalize (vTwist pos)^[n + 1] inftyTangle = T
    rintro ⟨e, hov, hl, hin, hSW, hSE, hNW, hNE⟩
    obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
      exists_thread_detach_detach_extendEdge (B := Fin 2 ⊕ Fin 2) T.edge_edge T.edge_ne
        (κ := fun i => 1 - i) (by decide) (by decide) (b₁ := endNW) (b₂ := endNE) (i₁ := 0)
        (i₂ := 3) (by decide) (by decide) (by decide)
    let f : Fin (n + 2) ≃ Fin (vTwist pos T).numCrossings :=
      finSuccEquivLast.trans (e.optionCongr.trans finSuccEquivLast.symm)
    let up : Fin T.numCrossings → Fin (vTwist pos T).numCrossings := Fin.castSucc
    let top : Fin (vTwist pos T).numCrossings := Fin.last T.numCrossings
    have hf : ∀ j : Fin (n + 1), f j.castSucc = up (e j) := fun j => by
      show finSuccEquivLast.symm (e.optionCongr (finSuccEquivLast j.castSucc)) = _
      rw [finSuccEquivLast_castSucc]
      exact finSuccEquivLast_symm_some (e j)
    have hf' : f (Fin.last (n + 1)) = top := by
      show finSuccEquivLast.symm (e.optionCongr (finSuccEquivLast (Fin.last _))) = _
      rw [finSuccEquivLast_last]
      rfl
    have hov' : ∀ c : Fin (T.numCrossings + 1), (vTwist pos T).oddOver c =
        if h : c.val < T.numCrossings then T.oddOver ⟨c.val, h⟩ else pos := fun c => rfl
    have hc : ∀ x y, T.edge (inl x) = inl y →
        (vTwist pos T).edge (inl (up x.1, x.2)) = inl (up y.1, y.2) := fun x y hxy => by
      have := hK (inl x)
      rw [hxy, hKslot, hKslot] at this
      exact this
    have hend : ∀ b x k, T.edge (inr b) = inl x → K (inr b) = k →
        (vTwist pos T).edge k = inl (up x.1, x.2) := fun b x k hb hk => by
      have := hK (inr b)
      rw [hb, hKslot, hk] at this
      exact this
    have htop : (vTwist pos T).edge (inl (top, 1)) = inl (up (e (Fin.last n)), 0) :=
      hend endNW (e (Fin.last n), 0) _ hNW hKb₁
    have htop' : (vTwist pos T).edge (inl (top, 2)) = inl (up (e (Fin.last n)), 3) :=
      hend endNE (e (Fin.last n), 3) _ hNE hKb₂
    refine ⟨f, fun j => ?_, hl, fun j => ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact (congrArg _ hf').trans ((hov' _).trans (dif_neg (lt_irrefl T.numCrossings)))
      · exact (congrArg _ (hf j)).trans ((hov' _).trans ((dif_pos (e j).isLt).trans (hov j)))
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.succ_last, hf, hf', ← htop, ← htop']
        exact ⟨(vTwist pos T).edge_edge _, (vTwist pos T).edge_edge _⟩
      · rw [← Fin.castSucc_succ, hf, hf]
        exact ⟨hc (e j.castSucc, 0) (e j.succ, 1) (hin j).1,
          hc (e j.castSucc, 3) (e j.succ, 2) (hin j).2⟩
    · rw [← Fin.castSucc_zero, hf]
      exact hend endSW (e 0, 1) _ hSW (hKend endSW (by decide) (by decide))
    · rw [← Fin.castSucc_zero, hf]
      exact hend endSE (e 0, 2) _ hSE (hKend endSE (by decide) (by decide))
    · rw [hf']
      exact ((vTwist pos T).edge_edge _).symm.trans (congrArg _ hD₁) |>.symm
    · rw [hf']
      exact ((vTwist pos T).edge_edge _).symm.trans (congrArg _ hD₂) |>.symm

section Row

/-- The crossings of the diagram `T` are those of a row of vertical bands of `m i + 1` crossings,
numbered by band and height, and its arcs are the usual ones. -/
private def IsRow {n : ℕ} (s : Fin (n + 1) → Bool) (m : Fin (n + 1) → ℕ) (T : TangleB.PD 2 2) :
    Prop :=
  ∃ e : (Σ i, Fin (m i + 1)) ≃ Fin T.numCrossings,
    (∀ i j, T.oddOver (e ⟨i, j⟩) = s i) ∧ T.loops = 0 ∧
    (∀ i, ∀ j : Fin (m i), T.edge (inl (e ⟨i, j.castSucc⟩, 0)) = inl (e ⟨i, j.succ⟩, 1) ∧
      T.edge (inl (e ⟨i, j.castSucc⟩, 3)) = inl (e ⟨i, j.succ⟩, 2)) ∧
    (∀ i : Fin n,
      T.edge (inl (e ⟨i.castSucc, Fin.last _⟩, 3)) = inl (e ⟨i.succ, Fin.last _⟩, 0) ∧
      T.edge (inl (e ⟨i.castSucc, 0⟩, 2)) = inl (e ⟨i.succ, 0⟩, 1)) ∧
    T.edge (inr endSW) = inl (e ⟨0, 0⟩, 1) ∧ T.edge (inr endSE) = inl (e ⟨Fin.last n, 0⟩, 2) ∧
    T.edge (inr endNW) = inl (e ⟨0, Fin.last _⟩, 0) ∧
    T.edge (inr endNE) = inl (e ⟨Fin.last n, Fin.last _⟩, 3)

/-- The first index of a dependent pair apart from the others. -/
private def splitFirst {n : ℕ} (β : Fin (n + 1) → Type) :
    (Σ i, β i) ≃ β 0 ⊕ Σ i : Fin n, β i.succ where
  toFun x := Fin.cases (motive := fun i => β i → β 0 ⊕ Σ i : Fin n, β i.succ) inl
    (fun i j => inr ⟨i, j⟩) x.1 x.2
  invFun := Sum.elim (Sigma.mk 0) fun x => ⟨x.1.succ, x.2⟩
  left_inv := by
    rintro ⟨i, j⟩
    cases i using Fin.cases <;> rfl
  right_inv := by rintro (j | j) <;> rfl

private theorem isRow_singleton (s : Fin 1 → Bool) (m : Fin 1 → ℕ) :
    IsRow s m ((vTwist (s 0))^[m 0 + 1] inftyTangle) := by
  obtain ⟨e, hov, hl, hin, hSW, hSE, hNW, hNE⟩ := exists_band_equiv (s 0) (m 0)
  exact ⟨(Equiv.uniqueSigma fun i => Fin (m i + 1)).trans e, Fin.forall_fin_one.2 hov, hl,
    Fin.forall_fin_one.2 hin, fun i => i.elim0, hSW, hSE, hNW, hNE⟩

private theorem IsRow.cons {n : ℕ} {s : Fin (n + 2) → Bool} {m : Fin (n + 2) → ℕ}
    {T : TangleB.PD 2 2} (h : IsRow (fun i => s i.succ) (fun i => m i.succ) T) :
    IsRow s m (tangleSum ((vTwist (s 0))^[m 0 + 1] inftyTangle) T) := by
  obtain ⟨e, hov, hl, hin, hside, hSW, hSE, hNW, hNE⟩ := h
  have hA := exists_band_equiv (s 0) (m 0)
  revert hA
  generalize (vTwist (s 0))^[m 0 + 1] inftyTangle = A
  rintro ⟨eA, hovA, hlA, hinA, hA₀, hA₁, hA₂, hA₃⟩
  obtain ⟨o₀, o₁, o₂, o₃, oN, oS, oA, oT, ol⟩ :=
    edges_tangleSum hA₀ hA₁ hA₂ hA₃ hSW hSE hNW hNE
  let f : (Σ i, Fin (m i + 1)) ≃ Fin (tangleSum A T).numCrossings :=
    (splitFirst fun i => Fin (m i + 1)).trans ((Equiv.sumCongr eA e).trans finSumFinEquiv)
  have hf₀ (c) : (tangleSum A T).oddOver (Fin.castAdd _ c) = A.oddOver c := by simp [tangleSum]
  have hf₁ (c) : (tangleSum A T).oddOver (Fin.natAdd _ c) = T.oddOver c := by simp [tangleSum]
  refine ⟨f, Fin.cases (fun j => ?_) fun i j => ?_, by rw [ol, hlA, hl],
    Fin.cases (fun j => ?_) fun i j => ?_, Fin.cases ?_ fun i => ?_, o₀, o₁, o₂, o₃⟩
  · exact (hf₀ _).trans (hovA j)
  · exact (hf₁ _).trans (hov i j)
  · exact ⟨oA (eA j.castSucc, 0) (eA j.succ, 1) (hinA j).1,
      oA (eA j.castSucc, 3) (eA j.succ, 2) (hinA j).2⟩
  · exact ⟨oT (e ⟨i, j.castSucc⟩, 0) (e ⟨i, j.succ⟩, 1) (hin i j).1,
      oT (e ⟨i, j.castSucc⟩, 3) (e ⟨i, j.succ⟩, 2) (hin i j).2⟩
  · exact ⟨oN, oS⟩
  · exact ⟨oT (e ⟨i.castSucc, Fin.last _⟩, 3) (e ⟨i.succ, Fin.last _⟩, 0) (hside i).1,
      oT (e ⟨i.castSucc, 0⟩, 2) (e ⟨i.succ, 0⟩, 1) (hside i).2⟩

end Row

/-- **The crossings and arcs of a pretzel diagram** with non-zero entries.  The crossings are
numbered by band and height, the bands from left to right.  Each crossing is joined by two arcs to
the next one above it, the top crossings of neighbouring bands by an arc from top right to top left
and the bottom ones likewise; the last band is next to the first. -/
theorem exists_pretzel_equiv {n : ℕ} (q : Fin (n + 1) → ℤ) {m : Fin (n + 1) → ℕ}
    (hm : ∀ i, (q i).natAbs = m i + 1) :
    ∃ e : (Σ i, Fin (m i + 1)) ≃ (pretzel (List.ofFn q)).Crossing,
      let P := pretzel (List.ofFn q)
      (∀ i j, P.oddOver (e ⟨i, j⟩) = decide (0 < q i)) ∧ P.loops = 0 ∧
      (∀ i, ∀ j : Fin (m i), P.edge (e ⟨i, j.castSucc⟩, 0) = (e ⟨i, j.succ⟩, 1) ∧
        P.edge (e ⟨i, j.castSucc⟩, 3) = (e ⟨i, j.succ⟩, 2)) ∧
      ∀ i, P.edge (e ⟨i, Fin.last _⟩, 3) = (e ⟨i + 1, Fin.last _⟩, 0) ∧
        P.edge (e ⟨i, 0⟩, 2) = (e ⟨i + 1, 0⟩, 1) := by
  have hrow : IsRow (fun i => decide (0 < q i)) m
      (((List.ofFn q).map fun k => rationalTangle [0, k]).foldr tangleSum zeroTangle) := by
    have hband (k : ℤ) (l : ℕ) (h : k.natAbs = l + 1) :
        rationalTangle [0, k] = (vTwist (decide (0 < k)))^[l + 1] inftyTangle := h ▸ rfl
    induction n with
    | zero =>
      rw [List.ofFn_succ, List.ofFn_zero, List.map_singleton, List.foldr_cons, List.foldr_nil,
        tangleSum_rightUnit, hband _ _ (hm 0)]
      exact isRow_singleton (fun i => decide (0 < q i)) m
    | succ n ih =>
      rw [List.ofFn_succ, List.map_cons, List.foldr_cons, hband _ _ (hm 0)]
      exact (ih (fun i => q i.succ) fun i => hm i.succ).cons
  obtain ⟨e, hov, hl, hin, hside, hSW, hSE, hNW, hNE⟩ := hrow
  have hP : pretzel (List.ofFn q) = numerator
      (((List.ofFn q).map fun k => rationalTangle [0, k]).foldr tangleSum zeroTangle) := by
    rw [pretzel, closedRow, List.map_map]
    rfl
  obtain ⟨cN, cS, cI, cl⟩ := edges_numerator hSW hSE hNW hNE
  rw [hP]
  refine ⟨e, fun i j => Eq.trans ?_ (hov i j), cl.trans hl, fun i j =>
    ⟨cI (_, 0) (_, 1) (hin i j).1, cI (_, 3) (_, 2) (hin i j).2⟩, Fin.lastCases ?_ fun i => ?_⟩
  · show PD.overOfOdd _ (e ⟨i, j⟩, 1) = _
    simp [PD.overOfOdd]
  · rw [Fin.last_add_one]
    exact ⟨((congrArg _ cN).symm.trans (PD.edge_edge _ _) :),
      ((congrArg _ cS).symm.trans (PD.edge_edge _ _) :)⟩
  · rw [Fin.coeSucc_eq_succ]
    exact ⟨cI (_, 3) (_, 0) (hside i).1, cI (_, 2) (_, 1) (hside i).2⟩

/-- The crossings and arcs of the pretzel diagram of three non-zero integers. -/
theorem exists_pretzel_three_equiv (q : Fin 3 → ℤ) {m : Fin 3 → ℕ}
    (hm : ∀ i, (q i).natAbs = m i + 1) :
    ∃ e : (Σ i, Fin (m i + 1)) ≃ (pretzel [q 0, q 1, q 2]).Crossing,
      let P := pretzel [q 0, q 1, q 2]
      (∀ i j, P.oddOver (e ⟨i, j⟩) = decide (0 < q i)) ∧ P.loops = 0 ∧
      (∀ i, ∀ j : Fin (m i), P.edge (e ⟨i, j.castSucc⟩, 0) = (e ⟨i, j.succ⟩, 1) ∧
        P.edge (e ⟨i, j.castSucc⟩, 3) = (e ⟨i, j.succ⟩, 2)) ∧
      ∀ i, P.edge (e ⟨i, Fin.last _⟩, 3) = (e ⟨i + 1, Fin.last _⟩, 0) ∧
        P.edge (e ⟨i, 0⟩, 2) = (e ⟨i + 1, 0⟩, 1) :=
  exists_pretzel_equiv q hm

end Diagram
