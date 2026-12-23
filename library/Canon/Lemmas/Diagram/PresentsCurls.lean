/-
Two curls of the code of a plane diagram as two loops of its curves.
-/
import Canon.Lemmas.Diagram.PresentsErase

/-!
# Curls of the code of a plane diagram

Let the oriented code `(P', o')` be the code of the plane diagram `D'`, in the sense of
`Diagram.PD.Presents`.  If `P'` is a code with two curls added one after the other on the same side
of a strand, in the sense of `Diagram.PD.AddsTwoCurls`, then a curve of `D'` passes two loops one
after the other within one turn, and the two loops turn the same way.

## Main results

* `Diagram.PD.IsMarking.exists_params_of_edges`: three consecutive arcs of a marked code that form
  two loops at two different crossings are passed by a curve of the plane diagram within one turn.
* `Diagram.PD.AddsTwoCurls.exists_loops_of_presents`: two curls of the code on the same side of a
  strand are two loops of the curve that turn the same way.
-/

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- A dart and the next dart counterclockwise at its crossing sit at the two different parameter
points of the crossing. -/
theorem IsMarking.not_sameParam_rot (h : P.IsMarking o D comp par) (d : P.Dart) :
    ¬ SameParam (comp d) (comp (P.rot d)) (par d) (par (P.rot d)) := by
  obtain ⟨c, i⟩ := d
  have h0 := h.comp_opp (c, 0)
  have h0' := h.par_opp (c, 0)
  have h1 := h.comp_opp (c, 1)
  have h1' := h.par_opp (c, 1)
  change comp (c, 2) = comp (c, 0) at h0
  change par (c, 2) = par (c, 0) at h0'
  change comp (c, 3) = comp (c, 1) at h1
  change par (c, 3) = par (c, 1) at h1'
  have hn := h.not_sameParam c
  fin_cases i
  · exact hn
  · show ¬ SameParam (comp (c, 1)) (comp (c, 2)) (par (c, 1)) (par (c, 2))
    rw [h0, h0']
    exact fun hs => hn hs.symm
  · show ¬ SameParam (comp (c, 2)) (comp (c, 3)) (par (c, 2)) (par (c, 3))
    rw [h0, h0', h1, h1']
    exact hn
  · show ¬ SameParam (comp (c, 3)) (comp (c, 0)) (par (c, 3)) (par (c, 0))
    rw [h1, h1']
    exact fun hs => hn hs.symm

/-- Two darts at the same crossing of the code sit over the same point of the plane. -/
theorem IsMarking.apply_eq_of_fst_eq (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hde : d.1 = e.1) : D (comp d) (par d) = D (comp e) (par e) := by
  rw [h.apply_dart_eq d, h.apply_dart_eq e, hde]

/-- Two darts that sit over the same point of the plane lie at the same crossing of the code. -/
theorem IsMarking.fst_eq_of_apply_eq (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hde : D (comp d) (par d) = D (comp e) (par e)) : d.1 = e.1 := by
  refine h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
  show D (comp (d.1, 0)) (par (d.1, 0)) = D (comp (e.1, 0)) (par (e.1, 0))
  rw [← h.apply_dart_eq d, ← h.apply_dart_eq e]
  exact hde

/-- **Two loops of the code are passed within one turn.**  Let the curve run out of a crossing
along the dart `u₁` and come back to the same crossing along the dart `v₁` at the other end of the
arc, then run on from there along an arc into a second crossing, where it leaves along the dart
`u₂` and comes back along the dart `v₂` at the other end of the arc of `u₂`.  Then the four
passages happen at parameters `p₁ < p₂ < q₁ < q₂ < p₁ + 2π` of one curve of the plane diagram. -/
theorem IsMarking.exists_params_of_edges (h : P.IsMarking o D comp par) {u₁ v₁ u₂ v₂ : P.Dart}
    (hu₁ : o.out u₁ = true) (e₁ : P.edge u₁ = v₁) (e₂ : P.edge (P.opp v₁) = P.opp u₂)
    (e₃ : P.edge u₂ = v₂) (hc₂ : v₂.1 = u₂.1) (hne : u₁.1 ≠ u₂.1)
    (hn₁ : ¬ SameParam (comp u₁) (comp v₁) (par u₁) (par v₁)) :
    ∃ (i : Fin k) (p₁ p₂ q₁ q₂ : ℝ), p₁ < p₂ ∧ p₂ < q₁ ∧ q₁ < q₂ ∧ q₂ < p₁ + 2 * Real.pi ∧
      SameParam (comp u₁) i (par u₁) p₁ ∧ SameParam (comp v₁) i (par v₁) p₂ ∧
      SameParam (comp u₂) i (par u₂) q₁ ∧ SameParam (comp v₂) i (par v₂) q₂ := by
  have hπ := Real.pi_pos
  have hb : ∀ x : Bool, (!x) = false → x = true := by decide
  have ho1 : o.out (P.opp v₁) = true := by rw [o.out_opp, ← e₁, o.out_edge, hu₁]; rfl
  have ho2 : o.out u₂ = true := by
    have h1 := o.out_edge (P.opp v₁)
    rw [e₂, o.out_opp, ho1] at h1
    exact hb _ h1
  obtain ⟨δ₁, hδ₁, hs₁, hf₁⟩ := h.2.2.2.2.2.1 u₁ hu₁
  obtain ⟨δ₂, hδ₂, hs₂, hf₂⟩ := h.2.2.2.2.2.1 (P.opp v₁) ho1
  obtain ⟨δ₃, hδ₃, hs₃, hf₃⟩ := h.2.2.2.2.2.1 u₂ ho2
  rw [e₁] at hs₁
  rw [e₂, h.comp_opp, h.par_opp, h.comp_opp, h.par_opp] at hs₂
  rw [e₃] at hs₃
  rw [h.comp_opp, h.par_opp] at hf₂
  -- the parameters of the four passages on the curve of `u₁`
  have s2 : SameParam (comp v₁) (comp u₁) (par v₁) (par u₁ + δ₁) := hs₁
  have s3 : SameParam (comp u₂) (comp u₁) (par u₂) (par u₁ + δ₁ + δ₂) := by
    obtain ⟨hc, m, hm⟩ := hs₁
    exact hs₂.trans ⟨hc, m, by linarith⟩
  have s4 : SameParam (comp v₂) (comp u₁) (par v₂) (par u₁ + δ₁ + δ₂ + δ₃) := by
    obtain ⟨hc, m, hm⟩ := s3
    exact hs₃.trans ⟨hc, m, by linarith⟩
  refine ⟨comp u₁, par u₁, par u₁ + δ₁, par u₁ + δ₁ + δ₂, par u₁ + δ₁ + δ₂ + δ₃, lt_add_of_pos_right
      _ hδ₁,
    lt_add_of_pos_right _ hδ₂, lt_add_of_pos_right _ hδ₃, ?_, SameParam.refl _ _, s2, s3, s4⟩
  -- the curve is back at the first crossing after one turn, not earlier
  by_contra hcon
  rw [not_lt] at hcon
  have hturn : D (comp u₁) (par u₁ + 2 * Real.pi) = D (comp u₁) (par u₁) :=
    D.apply_eq_of_sameParam ⟨rfl, 1, by push_cast; ring⟩
  have hcr : D (comp u₁) (par u₁ + 2 * Real.pi) ∈ D.crossings := hturn ▸ h.mem_crossings u₁
  have x2 : D (comp v₁) (par v₁) = D (comp u₁) (par u₁ + δ₁) := D.apply_eq_of_sameParam s2
  have x3 : D (comp u₂) (par u₂) = D (comp u₁) (par u₁ + δ₁ + δ₂) := D.apply_eq_of_sameParam s3
  have x4 : D (comp v₂) (par v₂) = D (comp u₁) (par u₁ + δ₁ + δ₂ + δ₃) :=
    D.apply_eq_of_sameParam s4
  have hne' : ∀ d : P.Dart, d.1 = u₂.1 → D (comp d) (par d) ≠ D (comp u₁) (par u₁) :=
    fun d hd heq => hne ((h.fst_eq_of_apply_eq heq).symm.trans hd)
  rcases lt_trichotomy (2 * Real.pi) δ₁ with hlt | heq | hgt
  · exact hf₁ (2 * Real.pi) ⟨mul_pos zero_lt_two hπ, hlt⟩ hcr
  · apply hn₁
    obtain ⟨hc, m, hm⟩ := s2
    exact ⟨hc.symm, -m - 1, by push_cast; linarith⟩
  · rcases lt_trichotomy (2 * Real.pi) (δ₁ + δ₂) with hlt | heq | hgt'
    · apply hf₂ (2 * Real.pi - δ₁) ⟨sub_pos.2 hgt, sub_lt_iff_lt_add'.2 hlt⟩
      have hsame : SameParam (comp v₁) (comp u₁) (par v₁ + (2 * Real.pi - δ₁))
          (par u₁ + 2 * Real.pi) := by
        obtain ⟨hc, m, hm⟩ := s2
        exact ⟨hc, m, by linarith⟩
      rw [D.apply_eq_of_sameParam hsame]
      exact hcr
    · apply hne' u₂ rfl
      rw [x3, ← hturn]
      congr 1
      linarith
    · rcases lt_trichotomy (2 * Real.pi) (δ₁ + δ₂ + δ₃) with hlt | heq | hgt''
      · apply hf₃ (2 * Real.pi - δ₁ - δ₂) ⟨sub_pos.2 (lt_sub_iff_add_lt'.2 hgt'), by linarith⟩
        have hsame : SameParam (comp u₂) (comp u₁) (par u₂ + (2 * Real.pi - δ₁ - δ₂))
            (par u₁ + 2 * Real.pi) := by
          obtain ⟨hc, m, hm⟩ := s3
          exact ⟨hc, m, by linarith⟩
        rw [D.apply_eq_of_sameParam hsame]
        exact hcr
      · apply hne' v₂ hc₂
        rw [x4, ← hturn]
        congr 1
        linarith
      · linarith

/-- **Two curls of the code on one side are two loops of the curve turning the same way.**  If
the code `P'` of the plane diagram `D'` is a code with two curls added one after the other on the
same side of a strand, then a curve of `D'` passes a double point at the parameters `p₁ < p₂` and
then another at `q₁ < q₂ < p₁ + 2π`, and the two loops turn the same way: the tangent at the
second parameter points to the right of the tangent at the first for both or for neither. -/
theorem AddsTwoCurls.exists_loops_of_presents {P P' : PD} {o' : P'.Orientation}
    {D' : PlaneDiagram k} (hc : AddsTwoCurls P P') (h' : P'.Presents o' D') :
    ∃ (i : Fin k) (p₁ p₂ q₁ q₂ : ℝ), p₁ < p₂ ∧ p₂ < q₁ ∧ q₁ < q₂ ∧ q₂ < p₁ + 2 * Real.pi ∧
      D' i p₁ = D' i p₂ ∧ D' i q₁ = D' i q₂ ∧
      (planeDet (deriv (D' i) p₁) (deriv (D' i) p₂) < 0 ↔
        planeDet (deriv (D' i) q₁) (deriv (D' i) q₂) < 0) := by
  obtain ⟨d₁, d₂, hne, e1, e2, e3, -, -⟩ := hc
  obtain ⟨comp, par, hm⟩ := h'
  have hπ := Real.pi_pos
  have hb : ∀ x : Bool, (!x) = false → x = true := by decide
  have hb' : ∀ x : Bool, (!x) = true → x = false := by decide
  -- the directions of the four darts of the two curls
  have o1 : o'.out (P'.rot d₁) = !o'.out d₁ := by rw [← e1, o'.out_edge]
  have o2 : o'.out (P'.rot d₂) = !o'.out d₂ := by rw [← e2, o'.out_edge]
  have o3 : o'.out d₂ = o'.out d₁ := by
    have h1 := o'.out_edge (P'.opp (P'.rot d₁))
    rw [e3, o'.out_opp, o'.out_opp, o1] at h1
    cases hx : o'.out d₁ <;> cases hy : o'.out d₂ <;> simp [hx, hy] at h1 ⊢
  cases hout : o'.out d₁
  · -- the curve runs through the second curl first, and both loops are passed clockwise
    have hu : o'.out (P'.rot d₂) = true := by rw [o2, o3, hout]; rfl
    obtain ⟨i, p₁, p₂, q₁, q₂, h12, h23, h34, h41, s1, s2, s3, s4⟩ :=
      hm.exists_params_of_edges (u₁ := P'.rot d₂) (v₁ := d₂) (u₂ := P'.rot d₁) (v₂ := d₁) hu
        (by rw [← e2, P'.edge_edge]) (by rw [← e3, P'.edge_edge]) (by rw [← e1, P'.edge_edge]) rfl
        (fun hc => hne hc.symm) (fun hs => hm.not_sameParam_rot d₂ hs.symm)
    have xp : D' i p₁ = D' i p₂ := by
      rw [← D'.apply_eq_of_sameParam s1, ← D'.apply_eq_of_sameParam s2]
      exact hm.apply_eq_of_fst_eq rfl
    have xq : D' i q₁ = D' i q₂ := by
      rw [← D'.apply_eq_of_sameParam s3, ← D'.apply_eq_of_sameParam s4]
      exact hm.apply_eq_of_fst_eq rfl
    refine ⟨i, p₁, p₂, q₁, q₂, h12, h23, h34, h41, xp, xq, ?_⟩
    have hp := hm.out_eq_rot_iff d₂
    rw [o2, o3, hout, D'.deriv_eq_of_sameParam s1, D'.deriv_eq_of_sameParam s2,
      planeDet_swap] at hp
    have hq := hm.out_eq_rot_iff d₁
    rw [o1, hout, D'.deriv_eq_of_sameParam s3, D'.deriv_eq_of_sameParam s4, planeDet_swap] at hq
    have np : ¬ planeDet (deriv (D' i) p₁) (deriv (D' i) p₂) < 0 := fun hlt =>
      Bool.noConfusion (hp.2 (neg_pos.2 hlt))
    have nq : ¬ planeDet (deriv (D' i) q₁) (deriv (D' i) q₂) < 0 := fun hlt =>
      Bool.noConfusion (hq.2 (neg_pos.2 hlt))
    exact ⟨fun hlt => absurd hlt np, fun hlt => absurd hlt nq⟩
  · -- the curve runs through the first curl first, and both loops are passed counterclockwise
    obtain ⟨i, p₁, p₂, q₁, q₂, h12, h23, h34, h41, s1, s2, s3, s4⟩ :=
      hm.exists_params_of_edges (u₁ := d₁) (v₁ := P'.rot d₁) (u₂ := d₂) (v₂ := P'.rot d₂) hout
        e1 e3 e2 rfl hne (hm.not_sameParam_rot d₁)
    have xp : D' i p₁ = D' i p₂ := by
      rw [← D'.apply_eq_of_sameParam s1, ← D'.apply_eq_of_sameParam s2]
      exact hm.apply_eq_of_fst_eq rfl
    have xq : D' i q₁ = D' i q₂ := by
      rw [← D'.apply_eq_of_sameParam s3, ← D'.apply_eq_of_sameParam s4]
      exact hm.apply_eq_of_fst_eq rfl
    have nsp : ¬ SameParam i i p₁ p₂ := fun hs =>
      hm.not_sameParam_rot d₁ ((s1.trans hs).trans s2.symm)
    have nsq : ¬ SameParam i i q₁ q₂ := fun hs =>
      hm.not_sameParam_rot d₂ ((s3.trans hs).trans s4.symm)
    refine ⟨i, p₁, p₂, q₁, q₂, h12, h23, h34, h41, xp, xq, ?_⟩
    have hp := hm.out_eq_rot_iff d₁
    rw [o1, hout, D'.deriv_eq_of_sameParam s1, D'.deriv_eq_of_sameParam s2] at hp
    have hq := hm.out_eq_rot_iff d₂
    rw [o2, o3, hout, D'.deriv_eq_of_sameParam s3, D'.deriv_eq_of_sameParam s4] at hq
    have np : planeDet (deriv (D' i) p₁) (deriv (D' i) p₂) < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hpos => Bool.noConfusion (hp.2 hpos))
        (D'.planeDet_deriv_ne_zero xp nsp)
    have nq : planeDet (deriv (D' i) q₁) (deriv (D' i) q₂) < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hpos => Bool.noConfusion (hq.2 hpos))
        (D'.planeDet_deriv_ne_zero xq nsq)
    exact ⟨fun _ => nq, fun _ => np⟩

end PD

end Diagram
