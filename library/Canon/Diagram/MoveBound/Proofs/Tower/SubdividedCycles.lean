/-
Subdividing edges without crossings of polygons that draw a code.
-/
import Canon.Lemmas.Diagram.Realization.Cycles

/-!
# Subdivided polygons

Closed polygons given by a successor on their vertices keep their diagram when edges without
passages get equally spaced further vertices.  This evens out the numbers of vertices of the
polygons.

## Main definitions and results

* `LowDimensionalTopology.Tower.subdividedPerm`, `LowDimensionalTopology.Tower.subdividedPoint`: the new polygons.
* `LowDimensionalTopology.Tower.isDiagramOfCycles_subdivided`: they draw the same code.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {W : Type*} (σ : Equiv.Perm W) (n : W → ℕ)

/-- The vertex after a vertex of the subdivided polygons. -/
private def subdividedNext (x : Σ w, Fin (n w + 1)) : Σ w, Fin (n w + 1) :=
  if h : x.2.val < n x.1 then ⟨x.1, ⟨x.2 + 1, by omega⟩⟩ else ⟨σ x.1, 0⟩

private theorem subdividedNext_injective : Function.Injective (subdividedNext σ n) := by
  rintro ⟨w, i⟩ ⟨w', i'⟩ h
  unfold subdividedNext at h
  split_ifs at h with h₁ h₂ h₂
  all_goals obtain ⟨e, e'⟩ := Sigma.mk.inj_iff.1 h
  · dsimp only at e
    subst e
    rw [heq_eq_eq, Fin.ext_iff] at e'
    simp only [Nat.add_right_cancel_iff] at e'
    rw [Fin.ext e']
  · dsimp only at e
    subst e
    exact absurd (congrArg Fin.val (eq_of_heq e')) (Nat.succ_ne_zero _)
  · dsimp only at e
    subst e
    exact absurd (congrArg Fin.val (eq_of_heq e')).symm (Nat.succ_ne_zero _)
  · dsimp only at e h₁ h₂
    obtain rfl := σ.injective e
    rw [Fin.ext (show i.val = i'.val by omega)]

/-- The successor on the vertices of the subdivided polygons. -/
def subdividedPerm [Finite W] : Equiv.Perm (Σ w, Fin (n w + 1)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (subdividedNext_injective σ n))

/-- The vertices of the subdivided polygons: `n w` new ones equally spaced on the edge at `w`. -/
def subdividedPoint (P : W → EuclideanSpace ℝ (Fin 3)) (x : Σ w, Fin (n w + 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  cyclePoint σ P (x.1, (x.2.val : ℝ) / (n x.1 + 1))

variable [Finite W] {σ n}

theorem subdividedPerm_of_lt {x : Σ w, Fin (n w + 1)} (h : x.2.val < n x.1) :
    subdividedPerm σ n x = ⟨x.1, ⟨x.2 + 1, by omega⟩⟩ :=
  dif_pos h

theorem subdividedPerm_of_not_lt {x : Σ w, Fin (n w + 1)} (h : ¬ x.2.val < n x.1) :
    subdividedPerm σ n x = ⟨σ x.1, 0⟩ :=
  dif_neg h

/-- A point of a new edge is a point of the edge that it subdivides. -/
theorem cyclePoint_subdivided (P : W → EuclideanSpace ℝ (Fin 3)) (x : Σ w, Fin (n w + 1))
    (s : ℝ) :
    cyclePoint (subdividedPerm σ n) (subdividedPoint σ n P) (x, s) =
      cyclePoint σ P (x.1, ((x.2.val : ℝ) + s) / (n x.1 + 1)) := by
  have hN : (n x.1 : ℝ) + 1 ≠ 0 := by positivity
  have h : subdividedPoint σ n P (subdividedPerm σ n x) =
      cyclePoint σ P (x.1, ((x.2.val : ℝ) + 1) / (n x.1 + 1)) := by
    by_cases h : x.2.val < n x.1
    · rw [subdividedPerm_of_lt h]
      simp [subdividedPoint]
    · have e : (x.2.val : ℝ) = n x.1 := by exact_mod_cast (by omega : x.2.val = n x.1)
      rw [subdividedPerm_of_not_lt h, e, div_self hN]
      simp [subdividedPoint, cyclePoint]
  simp only [cyclePoint] at h ⊢
  rw [h]
  simp only [subdividedPoint, cyclePoint, AffineMap.lineMap_apply_module]
  match_scalars <;> field_simp <;> ring

omit [Finite W] in
/-- A point of a new edge at a parameter below one lies on its old edge below one. -/
theorem subdivided_mem_Ico (x : Σ w, Fin (n w + 1)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ((x.2.val : ℝ) + s) / (n x.1 + 1) ∈ Ico (0 : ℝ) 1 := by
  have hi : (x.2.val : ℝ) ≤ n x.1 := by exact_mod_cast Nat.le_of_lt_succ x.2.isLt
  refine ⟨div_nonneg (by linarith [hs.1, (x.2.val.cast_nonneg : (0 : ℝ) ≤ _)]) (by positivity),
    (div_lt_one (by positivity)).2 (by linarith [hs.2])⟩

omit [Finite W] in
/-- The old place determines the new edge and the parameter on it. -/
private theorem eq_of_place_eq {w : W} {i i' : Fin (n w + 1)} {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (h : ((i.val : ℝ) + s) / (n w + 1) = ((i'.val : ℝ) + s') / (n w + 1)) : i = i' ∧ s = s' := by
  rw [div_left_inj' (by positivity)] at h
  have h₁ : (i.val : ℝ) < i'.val + 1 := by linarith [hs.1, hs'.2]
  have h₂ : (i'.val : ℝ) < i.val + 1 := by linarith [hs'.1, hs.2]
  have h₃ : i.val < i'.val + 1 := by exact_mod_cast h₁
  have h₄ : i'.val < i.val + 1 := by exact_mod_cast h₂
  obtain rfl : i = i' := Fin.ext (by omega)
  exact ⟨rfl, by linarith⟩

/-- Forward along the new polygons: the start of the `r`-th old edge is reached, with only inner
vertices and starts of earlier edges between. -/
theorem exists_pow_subdividedPerm (x : W) (r : ℕ) : ∃ r', r ≤ r' ∧
    (subdividedPerm σ n ^ r') ⟨x, 0⟩ = ⟨(σ ^ r) x, 0⟩ ∧
    ∀ q' < r', ∃ q < r, ∃ i : Fin (n ((σ ^ q) x) + 1),
      (subdividedPerm σ n ^ q') ⟨x, 0⟩ = ⟨(σ ^ q) x, i⟩ ∧ (q = 0 → i.val = q') := by
  induction r with
  | zero => exact ⟨0, le_rfl, rfl, fun q' hq' => absurd hq' (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨r', hr, hend, hbetween⟩ := ih
    set y := (σ ^ r) x
    have hsteps : ∀ j (hj : j < n y + 1),
        (subdividedPerm σ n ^ (r' + j)) ⟨x, 0⟩ = ⟨y, ⟨j, hj⟩⟩ := by
      intro j
      induction j with
      | zero => exact fun _ => hend
      | succ j ihj =>
        intro hj
        rw [← add_assoc, pow_succ', Equiv.Perm.mul_apply, ihj (by omega),
          subdividedPerm_of_lt (show j < n y by omega)]
    refine ⟨r' + n y + 1, by omega, ?_, fun q' hq' => ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, hsteps (n y) (Nat.lt_succ_self _),
        subdividedPerm_of_not_lt (lt_irrefl (n y)), pow_succ', Equiv.Perm.mul_apply]
    · rcases lt_or_ge q' r' with h | h
      · obtain ⟨q, hq, i, hi, hi0⟩ := hbetween q' h
        exact ⟨q, hq.trans (Nat.lt_succ_self _), i, hi, hi0⟩
      · have hj : q' - r' < n y + 1 := by omega
        refine ⟨r, Nat.lt_succ_self _, ⟨q' - r', hj⟩, ?_, fun h0 => ?_⟩
        · rw [← hsteps (q' - r') hj, Nat.add_sub_cancel' h]
        · rcases Nat.eq_zero_or_pos r' with e | e
          · simp [e]
          · obtain ⟨q, hq, -⟩ := hbetween 0 e
            omega

/-- One cycle of the old polygons gives one of the new. -/
theorem sameCycle_subdivided {x y : Σ w, Fin (n w + 1)} (h : σ.SameCycle x.1 y.1) :
    (subdividedPerm σ n).SameCycle x y := by
  have hstart : ∀ z : Σ w, Fin (n w + 1), (subdividedPerm σ n).SameCycle ⟨z.1, 0⟩ z := fun z => by
    obtain ⟨r', -, hend, -⟩ := exists_pow_subdividedPerm (σ := σ) (n := n) z.1 0
    have hj : ∀ j (hj : j < n z.1 + 1),
        (subdividedPerm σ n).SameCycle ⟨z.1, 0⟩ ⟨z.1, ⟨j, hj⟩⟩ := by
      intro j
      induction j with
      | zero => exact fun _ => Equiv.Perm.SameCycle.refl _ _
      | succ j ihj =>
        intro hj
        refine (ihj (by omega)).trans ?_
        rw [← subdividedPerm_of_lt (σ := σ) (x := ⟨z.1, ⟨j, by omega⟩⟩) (show j < n z.1 by omega)]
        exact (Equiv.Perm.sameCycle_apply_right).2 (Equiv.Perm.SameCycle.refl _ _)
    exact hj z.2.val z.2.isLt
  obtain ⟨r, hr⟩ := h.exists_nat_pow_eq
  obtain ⟨r', -, hend, -⟩ := exists_pow_subdividedPerm (σ := σ) (n := n) x.1 r
  rw [hr] at hend
  exact (hstart x).symm.trans ((Equiv.Perm.SameCycle.trans
    ⟨(r' : ℤ), by rw [zpow_natCast, hend]⟩ (hstart y)))

/-- **The subdivided polygons draw the same code**, if no edge with a passage is subdivided. -/
theorem isDiagramOfCycles_subdivided {D : PD} {P : W → EuclideanSpace ℝ (Fin 3)}
    {a b : D.Crossing → W × ℝ} {out : D.Dart → Bool} (h : D.IsDiagramOfCycles σ P a b out)
    (hn : ∀ c, n (a c).1 = 0 ∧ n (b c).1 = 0) :
    D.IsDiagramOfCycles (subdividedPerm σ n) (subdividedPoint σ n P)
      (fun c => (⟨(a c).1, 0⟩, (a c).2)) (fun c => (⟨(b c).1, 0⟩, (b c).2)) out := by
  have hpt : ∀ p : W × ℝ, n p.1 = 0 →
      cyclePoint (subdividedPerm σ n) (subdividedPoint σ n P) (⟨p.1, 0⟩, p.2) =
        cyclePoint σ P p := by
    intro p hp
    rw [cyclePoint_subdivided]
    simp [hp]
  have hone : ∀ (w : W) (i : Fin (n w + 1)), n w = 0 → i = 0 := fun w i hw =>
    Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
  have hback : ∀ (p : (Σ w, Fin (n w + 1)) × ℝ), p.2 ∈ Ico (0 : ℝ) 1 → ∀ q : W × ℝ,
      n q.1 = 0 → (p.1.1, ((p.1.2.val : ℝ) + p.2) / (n p.1.1 + 1)) = q →
      p = (⟨q.1, 0⟩, q.2) := by
    rintro ⟨⟨w, i⟩, s⟩ hs q hq rfl
    obtain rfl := hone w i hq
    simp [hq]
  exact {
    injOn := fun p hp q hq hpq => by
      rw [cyclePoint_subdivided, cyclePoint_subdivided] at hpq
      obtain ⟨e₁, e₂⟩ := Prod.mk.injEq .. ▸ h.injOn ⟨mem_univ _, subdivided_mem_Ico _ hp.2⟩
        ⟨mem_univ _, subdivided_mem_Ico _ hq.2⟩ hpq
      obtain ⟨⟨w, i⟩, s⟩ := p
      obtain ⟨⟨w', i'⟩, s'⟩ := q
      dsimp only at e₁
      subst e₁
      obtain ⟨rfl, rfl⟩ := eq_of_place_eq hp.2 hq.2 e₂
      rfl
    edge_injective := fun x y hxy => h.edge_injective (by
      have := congrArg Sigma.fst hxy
      rcases x with c | c <;> rcases y with c' | c' <;> exact this)
    mem_a := h.mem_a
    mem_b := h.mem_b
    shadow_eq := fun c => by rw [hpt _ (hn c).1, hpt _ (hn c).2]; exact h.shadow_eq c
    turn_pos := fun c => by
      have e : ∀ w, n w = 0 → subdividedPoint σ n P ⟨w, 0⟩ = P w ∧
          subdividedPoint σ n P (subdividedPerm σ n ⟨w, 0⟩) = P (σ w) := fun w hw => by
        rw [subdividedPerm_of_not_lt (by simp [hw])]
        simp [subdividedPoint, cyclePoint]
      have := h.turn_pos c
      simpa only [cycleTurn, (e _ (hn c).1).1, (e _ (hn c).1).2, (e _ (hn c).2).1,
        (e _ (hn c).2).2] using this
    over_iff := fun c => by rw [hpt _ (hn c).1, hpt _ (hn c).2]; exact h.over_iff c
    eq_passage := fun p hp q hq hne hsh => by
      rw [cyclePoint_subdivided, cyclePoint_subdivided] at hsh
      obtain ⟨⟨w, i⟩, s⟩ := p
      obtain ⟨⟨w', i'⟩, s'⟩ := q
      obtain ⟨c, hc⟩ := h.eq_passage _ ⟨mem_univ _, subdivided_mem_Ico _ hp.2⟩ _
        ⟨mem_univ _, subdivided_mem_Ico _ hq.2⟩ (fun e => by
          obtain ⟨e₁, e₂⟩ := Prod.mk.injEq .. ▸ e
          subst e₁
          obtain ⟨rfl, rfl⟩ := eq_of_place_eq hp.2 hq.2 e₂
          exact hne rfl) hsh
      exact ⟨c, hc.imp
        (fun g => ⟨hback _ hp.2 _ (hn c).1 g.1, hback _ hq.2 _ (hn c).2 g.2⟩)
        fun g => ⟨hback _ hp.2 _ (hn c).2 g.1, hback _ hq.2 _ (hn c).1 g.2⟩⟩
    out_edge := h.out_edge
    out_opp := h.out_opp
    next := fun d hd => by
      obtain ⟨r, hr, hend, hno⟩ := h.next d hd
      have hsplit : ∀ d' : D.Dart, cyclePassage (fun c =>
          ((⟨(a c).1, 0⟩ : Σ w, Fin (n w + 1)), (a c).2))
          (fun c => (⟨(b c).1, 0⟩, (b c).2)) d' =
            (⟨(cyclePassage a b d').1, 0⟩, (cyclePassage a b d').2) := fun d' => by
        exact (apply_ite (fun p : W × ℝ => ((⟨p.1, 0⟩ : Σ w, Fin (n w + 1)), p.2)) _ _ _).symm
      obtain ⟨r', hr', hend', hbetween⟩ :=
        exists_pow_subdividedPerm (σ := σ) (n := n) (cyclePassage a b d).1 r
      refine ⟨r', by omega, ?_, fun q' hq0 hq' d' => ?_⟩
      · rw [hsplit, hsplit, hend', hend]
      · rw [hsplit, hsplit]
        intro e
        obtain ⟨q, hq, i, hi, hi0⟩ := hbetween q' hq'
        rw [hi] at e
        obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
        rcases Nat.eq_zero_or_pos q with rfl | hq1
        · have : i.val = 0 := by
            generalize hy : (σ ^ 0) (cyclePassage a b d).1 = y at i e₁ e₂
            subst e₁
            rw [heq_eq_eq] at e₂
            simp [← e₂]
          exact absurd ((hi0 rfl).symm.trans this) (by omega)
        · exact hno q hq1 hq d' e₁ }

end LowDimensionalTopology.Tower
