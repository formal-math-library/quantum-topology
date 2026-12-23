/-
Adding triangles far away to polygons given by a successor on their vertices.
-/
import Canon.Lemmas.Diagram.Realization.Cycles

/-!
# Components without crossings

A code records the number of its components without crossings.  A family of polygons that draws
the crossings of a code (`Diagram.PD.IsDiagramOfCycles`) is completed by one triangle for each
such component, placed to the right of all the other polygons, where the shadows of the triangles
meet neither each other nor the rest.

* `Diagram.loopPerm`, `Diagram.loopPosition`: the successor and the points of the enlarged family.
* `Diagram.PD.IsDiagramOfCycles.sum_loops`: the enlarged family still draws the code.
* `Diagram.PD.IsDiagramOfCycles.exists_isDiagramOfPolygons_of_forall_sameCycle`: a family all of
  whose polygons pass through crossings gives, with the triangles, polygons whose diagram is the
  code.
-/

open Set

namespace Diagram

variable {W : Type*}

/-- The successor on the vertices of a family of polygons enlarged by `l` triangles. -/
def loopPerm (σ : Equiv.Perm W) (l : ℕ) : Equiv.Perm (W ⊕ Fin l × Fin 3) :=
  Equiv.sumCongr σ (Equiv.prodCongr (Equiv.refl (Fin l)) (Equiv.addRight (1 : Fin 3)))

/-- The points of a family of polygons enlarged by `l` triangles: the `i`-th triangle has the
vertices `(R + 3 i, 0, 0)`, `(R + 3 i + 1, 0, 0)`, `(R + 3 i, 1, 0)`. -/
noncomputable def loopPosition (P : W → EuclideanSpace ℝ (Fin 3)) (l : ℕ) (R : ℝ) :
    W ⊕ Fin l × Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim P fun x =>
    (![!₂[R + 3 * (x.1 : ℕ), 0, 0], !₂[R + 3 * (x.1 : ℕ) + 1, 0, 0], !₂[R + 3 * (x.1 : ℕ), 1, 0]] :
      Fin 3 → EuclideanSpace ℝ (Fin 3)) x.2

section

variable (σ : Equiv.Perm W) (P : W → EuclideanSpace ℝ (Fin 3)) (l : ℕ) (R : ℝ)

/-- On the given polygons nothing changes. -/
theorem cyclePoint_loop_inl (w : W) (s : ℝ) :
    cyclePoint (loopPerm σ l) (loopPosition P l R) (Sum.inl w, s) = cyclePoint σ P (w, s) :=
  rfl

/-- The shadow of a point of a triangle. -/
theorem polygonShadow_loop_inr (i : Fin l) (r : Fin 3) (s : ℝ) :
    polygonShadow (cyclePoint (loopPerm σ l) (loopPosition P l R) (Sum.inr (i, r), s)) =
      (![(R + 3 * (i : ℕ) + s, 0), (R + 3 * (i : ℕ) + 1 - s, s), (R + 3 * (i : ℕ), 1 - s)] :
        Fin 3 → ℝ × ℝ) r := by
  have hn : loopPerm σ l (Sum.inr (i, r)) = Sum.inr (i, r + 1) := rfl
  refine Prod.ext ?_ ?_
  · show cyclePoint _ _ (Sum.inr (i, r), s) 0 = _
    rw [cyclePoint_apply, hn]
    fin_cases r <;> simp [loopPosition] <;> ring
  · show cyclePoint _ _ (Sum.inr (i, r), s) 1 = _
    rw [cyclePoint_apply, hn]
    fin_cases r <;> simp [loopPosition]

/-- The first coordinate of a point of the `i`-th triangle lies between `R + 3 i` and
`R + 3 i + 1`. -/
theorem loop_fst_mem (i : Fin l) (r : Fin 3) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    (polygonShadow (cyclePoint (loopPerm σ l) (loopPosition P l R) (Sum.inr (i, r), s))).1 ∈
      Icc (R + 3 * (i : ℕ)) (R + 3 * (i : ℕ) + 1) := by
  rw [polygonShadow_loop_inr]
  obtain ⟨h0, h1⟩ := hs
  fin_cases r <;> simp <;> constructor <;> linarith

/-- Two points of the triangles with the same shadow are the same point of the same edge. -/
theorem loop_shadow_inj {x y : Fin l × Fin 3} {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hs' : s' ∈ Ico (0 : ℝ) 1)
    (heq : polygonShadow (cyclePoint (loopPerm σ l) (loopPosition P l R) (Sum.inr x, s)) =
      polygonShadow (cyclePoint (loopPerm σ l) (loopPosition P l R) (Sum.inr y, s'))) :
    x = y ∧ s = s' := by
  obtain ⟨i, r⟩ := x
  obtain ⟨i', r'⟩ := y
  have h1 := loop_fst_mem σ P l R i r hs
  have h2 := loop_fst_mem σ P l R i' r' hs'
  rw [heq] at h1
  have hii : i = i' := by
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ ((i' : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [h1.1, h1.2, h2.1, h2.2]
    · have : ((i' : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith [h1.1, h1.2, h2.1, h2.2]
  subst hii
  rw [polygonShadow_loop_inr, polygonShadow_loop_inr] at heq
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  fin_cases r <;> fin_cases r' <;> simp at heq <;>
    first
    | exact ⟨rfl, by linarith [heq.1, heq.2]⟩
    | exact ⟨rfl, by linarith⟩
    | (exfalso; linarith [heq.1, heq.2])

/-- A point of the given polygons, which lie to the left of `R`, and a point of a triangle have
different shadows. -/
theorem loop_shadow_ne (hR : ∀ w, P w 0 < R) (w : W) (x : Fin l × Fin 3) {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) :
    polygonShadow (cyclePoint σ P (w, s)) ≠
      polygonShadow (cyclePoint (loopPerm σ l) (loopPosition P l R) (Sum.inr x, s')) := by
  intro heq
  have h1 := loop_fst_mem σ P l R x.1 x.2 hs'
  rw [← heq] at h1
  have h2 : (polygonShadow (cyclePoint σ P (w, s))).1 < R := by
    show cyclePoint σ P (w, s) 0 < R
    rw [cyclePoint_apply]
    nlinarith [hR w, hR (σ w), hs.1, hs.2]
  have h3 : (0 : ℝ) ≤ ((x.1 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith [h1.1]

/-- On the given polygons the successor of the enlarged family is the given one. -/
theorem loopPerm_pow_inl (w : W) (q : ℕ) :
    (loopPerm σ l ^ q) (Sum.inl w) = Sum.inl ((σ ^ q) w) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    rfl

/-- A function that is not changed by a permutation is constant on its cycles. -/
theorem eq_of_sameCycle {X Y : Type*} {τ : Equiv.Perm X} {g : X → Y} (hg : ∀ x, g (τ x) = g x)
    {x y : X} (hxy : τ.SameCycle x y) : g x = g y := by
  have key : ∀ (z : ℤ) (x : X), g ((τ ^ z) x) = g x := by
    intro z
    induction z using Int.induction_on with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hg]
    | pred n ih =>
      intro x
      have hx : τ (τ⁻¹ x) = x := τ.apply_symm_apply x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hg (τ⁻¹ x), hx]
  obtain ⟨z, rfl⟩ := hxy
  exact (key z x).symm

end

section Loops

variable {D : PD} {σ : Equiv.Perm W} {P : W → EuclideanSpace ℝ (Fin 3)}
  {a b : D.Crossing → W × ℝ} {out : D.Dart → Bool}

/-- The passage of a dart in the enlarged family. -/
theorem cyclePassage_loop (d : D.Dart) :
    cyclePassage (fun c => ((Sum.inl (a c).1 : W ⊕ Fin D.loops × Fin 3), (a c).2))
      (fun c => (Sum.inl (b c).1, (b c).2)) d =
        (Sum.inl (cyclePassage a b d).1, (cyclePassage a b d).2) := by
  unfold cyclePassage
  split_ifs <;> rfl

/-- A family of polygons that draws the crossings of a code and lies to the left of `R` still
draws them when triangles are added to the right of `R`. -/
theorem PD.IsDiagramOfCycles.sum_loops (h : D.IsDiagramOfCycles σ P a b out) (l : ℕ) {R : ℝ}
    (hR : ∀ w, P w 0 < R) :
    D.IsDiagramOfCycles (loopPerm σ l) (loopPosition P l R)
      (fun c => (Sum.inl (a c).1, (a c).2)) (fun c => (Sum.inl (b c).1, (b c).2)) out where
  injOn := by
    rintro ⟨x | x, s⟩ hp ⟨y | y, s'⟩ hq hpq
    · have := h.injOn (x₁ := (x, s)) ⟨mem_univ _, hp.2⟩ (x₂ := (y, s')) ⟨mem_univ _, hq.2⟩ hpq
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exact absurd (congrArg polygonShadow hpq) (loop_shadow_ne σ P l R hR x y hp.2 hq.2)
    · exact absurd (congrArg polygonShadow hpq).symm (loop_shadow_ne σ P l R hR y x hq.2 hp.2)
    · obtain ⟨h1, h2⟩ := loop_shadow_inj σ P l R hp.2 hq.2 (congrArg polygonShadow hpq)
      exact Prod.ext (congrArg Sum.inr h1) h2
  edge_injective := by
    intro x y hxy
    refine h.edge_injective ?_
    rcases x with c | c <;> rcases y with c' | c' <;> exact Sum.inl.inj hxy
  mem_a := h.mem_a
  mem_b := h.mem_b
  shadow_eq := h.shadow_eq
  turn_pos := h.turn_pos
  over_iff := h.over_iff
  eq_passage := by
    rintro ⟨x | x, s⟩ hp ⟨y | y, s'⟩ hq hne hsh
    · obtain ⟨c, hc⟩ := h.eq_passage (x, s) ⟨mem_univ _, hp.2⟩ (y, s') ⟨mem_univ _, hq.2⟩
        (fun heq => hne (by rw [Prod.mk.injEq] at heq; rw [heq.1, heq.2])) hsh
      refine ⟨c, ?_⟩
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [← h1], by rw [← h2]⟩
      · exact Or.inr ⟨by rw [← h1], by rw [← h2]⟩
    · exact absurd hsh (loop_shadow_ne σ P l R hR x y hp.2 hq.2)
    · exact absurd hsh.symm (loop_shadow_ne σ P l R hR y x hq.2 hp.2)
    · obtain ⟨h1, h2⟩ := loop_shadow_inj σ P l R hp.2 hq.2 hsh
      exact absurd (Prod.ext (congrArg Sum.inr h1) h2) hne
  out_edge := h.out_edge
  out_opp := h.out_opp
  next := by
    intro d hd
    obtain ⟨r, hr, hσ, hfree⟩ := h.next d hd
    refine ⟨r, hr, ?_, fun q hq0 hq d' hdd => ?_⟩
    · unfold cyclePassage at hσ ⊢
      split_ifs at hσ ⊢ <;> rw [loopPerm_pow_inl, hσ]
    · refine hfree q hq0 hq d' ?_
      unfold cyclePassage at hdd ⊢
      split_ifs at hdd ⊢ <;>
      · rw [loopPerm_pow_inl] at hdd
        exact Sum.inl.inj hdd

/-- A family of polygons that draws the crossings of a code, every polygon passing through a
crossing, gives together with one triangle for each component without crossings a polygonal link
whose diagram is the code. -/
theorem PD.IsDiagramOfCycles.exists_isDiagramOfPolygons_of_forall_sameCycle [Finite W]
    (h : D.IsDiagramOfCycles σ P a b out)
    (hall : ∀ w, ∃ c, σ.SameCycle (a c).1 w ∨ σ.SameCycle (b c).1 w) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ w, P w 0 < R := by
    obtain ⟨M, hM⟩ := Finite.bddAbove_range fun w => P w 0
    exact ⟨M + 1, fun w => lt_of_le_of_lt (hM ⟨w, rfl⟩) (lt_add_one M)⟩
  have hg : ∀ x : W ⊕ Fin D.loops × Fin 3,
      Sum.elim (fun _ => (none : Option (Fin D.loops))) (fun y => some y.1)
          (loopPerm σ D.loops x) =
        Sum.elim (fun _ => (none : Option (Fin D.loops))) (fun y => some y.1) x := by
    rintro (w | ⟨j, r⟩) <;> rfl
  have hinl : ∀ x w : W, σ.SameCycle x w →
      (loopPerm σ D.loops).SameCycle (Sum.inl x) (Sum.inl w) := by
    intro x w hc
    obtain ⟨q, hq⟩ := hc.exists_nat_pow_eq
    exact ⟨(q : ℤ), by rw [zpow_natCast, loopPerm_pow_inl, hq]⟩
  refine (h.sum_loops D.loops hR).exists_isDiagramOfPolygons (fun i => Sum.inr (i, 0))
    (fun i i' hs => ?_) (fun i c => ⟨fun hs => ?_, fun hs => ?_⟩) ?_
  · have := eq_of_sameCycle hg hs
    simpa using this
  · have := eq_of_sameCycle hg hs
    simp at this
  · have := eq_of_sameCycle hg hs
    simp at this
  · rintro (w | ⟨i, r⟩)
    · obtain ⟨c, hc | hc⟩ := hall w
      · exact Or.inr ⟨c, Or.inl (hinl _ _ hc)⟩
      · exact Or.inr ⟨c, Or.inr (hinl _ _ hc)⟩
    · refine Or.inl ⟨i, ?_⟩
      fin_cases r
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

end Loops

end Diagram
