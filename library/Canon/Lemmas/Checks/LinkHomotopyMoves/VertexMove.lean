/-
Moving one vertex of a polygonal link.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.NearlyGeneral
import Canon.Lemmas.Checks.LinkHomotopyMoves.Related

/-!
# Moving one vertex of a polygonal link

One vertex of a family of polygons in general position moves straight to a good new place, and
different components stay disjoint.  Then the family is a link at all times except finitely many,
when a component crosses itself once.

## Main results

* `Checks.LinkHomotopyMoves.IsNearlyGeneral.exists_hasCrossing`
-/

open Set Filter Real LinkHomotopy AffineMap
open scoped Topology

namespace Checks.LinkHomotopyMoves

variable {ι : Type*} {N : ℕ} [NeZero N] {u : ι × ZMod N → ℂ × ℝ} {x : ι × ZMod N}

/-- Near an inner point of an edge the polygon is straight. -/
theorem eventually_polygonLink_add (u : ι × ZMod N → ℂ × ℝ) (i : ι) (k : ℤ) {r : ℝ} (h0 : 0 < r)
    (h1 : r < 1) : ∀ᶠ p in 𝓝 (0 : ℝ), polygonLink u i ((k + r) / N * (2 * π) + p) =
      polygonLink u i ((k + r) / N * (2 * π)) +
        p • ((N / (2 * π)) • (u (next (i, (k : ZMod N))) - u (i, (k : ZMod N)))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpi := Real.pi_pos
  have e1 : ∀ᶠ p in 𝓝 (0 : ℝ), r + p * (N / (2 * π)) < 1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  have e2 : ∀ᶠ p in 𝓝 (0 : ℝ), 0 < r + p * (N / (2 * π)) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)
  filter_upwards [e1, e2] with p e1 e2
  have : (k + r) / N * (2 * π) + p = (k + (r + p * (N / (2 * π)))) / N * (2 * π) := by
    field_simp
    ring
  rw [this, polygonLink_edge u i k e2.le e1.le, polygonLink_edge u i k h0.le h1.le,
    lineMap_apply_module', lineMap_apply_module', next]
  module

/-- Parameters at the same place of the same edge differ by a multiple of the period. -/
theorem exists_eq_add_of_cast_eq {k l : ℤ} (h : (k : ZMod N) = l) (r : ℝ) :
    ∃ m : ℤ, (k + r) / N * (2 * π) = (l + r) / N * (2 * π) + m * (2 * π) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub l k N).1 h.symm
  refine ⟨m, ?_⟩
  have : (k : ℝ) = l + N * m := by
    have : (k : ℝ) - l = N * m := by exact_mod_cast hm
    linarith
  rw [this]
  field_simp
  ring

/-- Parameters that differ by a multiple of the period are at the same place of the same edge. -/
theorem cast_eq_of_sub_eq {k l m : ℤ} {r r' : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (h0' : 0 ≤ r')
    (h1' : r' < 1) (h : (k + r) / N * (2 * π) - (l + r') / N * (2 * π) = m * (2 * π)) :
    (k : ZMod N) = l ∧ r = r' := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpi := Real.pi_pos
  have e1 : (k : ℝ) - l - m * N = r' - r := by
    field_simp at h
    linarith
  have e2 : k - l - m * N = 0 := by
    have g1 : ((k - l - m * N : ℤ) : ℝ) < 1 := by
      push_cast
      linarith
    have g2 : (-1 : ℝ) < ((k - l - m * N : ℤ) : ℝ) := by
      push_cast
      linarith
    have g1' : k - l - m * N < 1 := by exact_mod_cast g1
    have g2' : -1 < k - l - m * N := by exact_mod_cast g2
    omega
  constructor
  · have e3 := congrArg (Int.cast : ℤ → ZMod N) e2
    push_cast at e3
    rwa [ZMod.natCast_self, mul_zero, sub_zero, sub_eq_zero] at e3
  · have e3 : ((k - l - m * N : ℤ) : ℝ) = 0 := by rw [e2, Int.cast_zero]
    push_cast at e3
    linarith

omit [NeZero N] in
/-- Edges with independent directions meet at one place only. -/
theorem EdgesCross.param_unique {e f : ι × ZMod N} {r r' r₁ r₁' : ℝ} {v : ℂ × ℝ}
    (hc : EdgesCross u e f r r') (hc₁ : EdgesCross u e f r₁ r₁')
    (hli : LinearIndependent ℝ ![u (next e) - u e, u (next f) - u f, v]) :
    r = r₁ ∧ r' = r₁' := by
  have h := Fintype.linearIndependent_iff.1 hli ![r - r₁, -(r' - r₁'), 0] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := hc.eq
    have h2 := hc₁.eq
    rw [lineMap_apply_module', lineMap_apply_module', ← sub_eq_zero] at h1 h2
    rw [← sub_self (0 : ℂ × ℝ)]
    nth_rw 1 [← h1]
    rw [← h2]
    module)
  exact ⟨sub_eq_zero.1 (h 0), sub_eq_zero.1 (neg_eq_zero.1 (h 1))⟩

/-- Crossing edges of a nearly general family are its only double point. -/
theorem IsNearlyGeneral.hasCrossing (h : IsNearlyGeneral u x) (hN : 5 ≤ N) {i : ι} {k l : ℤ}
    {r r' : ℝ} (hc : EdgesCross u (i, (k : ZMod N)) (i, (l : ZMod N)) r r')
    (hx : x = (i, (k : ZMod N)) ∨ x = next (i, (k : ZMod N))) {v : ℂ × ℝ}
    (hli : LinearIndependent ℝ ![u (next (i, (k : ZMod N))) - u (i, (k : ZMod N)),
      u (next (i, (l : ZMod N))) - u (i, (l : ZMod N)), v]) :
    HasCrossing (polygonLink u) i ((k + r) / N * (2 * π)) ((l + r') / N * (2 * π))
      ((N / (2 * π)) • (u (next (i, (k : ZMod N))) - u (i, (k : ZMod N))))
      ((N / (2 * π)) • (u (next (i, (l : ZMod N))) - u (i, (l : ZMod N)))) where
  eq := by
    rw [polygonLink_edge u i k hc.pos.le hc.lt_one.le, polygonLink_edge u i l hc.pos'.le
      hc.lt_one'.le]
    exact hc.eq
  ne m hm := hc.ne (Prod.ext rfl
    (cast_eq_of_sub_eq hc.pos.le hc.lt_one hc.pos'.le hc.lt_one' hm).1)
  only j j' y z hyz := by
    obtain ⟨k₁, r₁, h0, h1, rfl⟩ := exists_edge_right (N := N) y
    obtain ⟨l₁, r₁', h0', h1', rfl⟩ := exists_edge_right (N := N) z
    rw [polygonLink_edge u j k₁ h0 h1.le, polygonLink_edge u j' l₁ h0' h1'.le] at hyz
    rcases h.meet_cases hN (e := (j, (k₁ : ZMod N))) (f := (j', (l₁ : ZMod N))) h0 h1 h0' h1' hyz
      with ⟨he, rfl⟩ | ⟨hc₁, hx₁ | hx₁⟩
    · obtain ⟨m, hm⟩ := exists_eq_add_of_cast_eq (Prod.mk.inj he).2 r₁
      exact Or.inl ⟨(Prod.mk.inj he).1, m, by linarith⟩
    · obtain ⟨e1, e2⟩ := h.edgesCross_unique hN hc hx hc₁ hx₁
      rw [← e1, ← e2] at hc₁
      obtain ⟨rfl, rfl⟩ := hc.param_unique hc₁ hli
      obtain ⟨m, hm⟩ := exists_eq_add_of_cast_eq (Prod.mk.inj e1).2.symm r
      obtain ⟨m', hm'⟩ := exists_eq_add_of_cast_eq (Prod.mk.inj e2).2.symm r'
      exact Or.inr ⟨(Prod.mk.inj e1).1.symm, (Prod.mk.inj e2).1.symm, m, m', Or.inl ⟨hm, hm'⟩⟩
    · obtain ⟨e1, e2⟩ := h.edgesCross_unique hN hc hx hc₁.symm hx₁
      rw [← e1, ← e2] at hc₁
      obtain ⟨rfl, rfl⟩ := hc.param_unique hc₁.symm hli
      obtain ⟨m, hm⟩ := exists_eq_add_of_cast_eq (Prod.mk.inj e1).2.symm r
      obtain ⟨m', hm'⟩ := exists_eq_add_of_cast_eq (Prod.mk.inj e2).2.symm r'
      exact Or.inr ⟨(Prod.mk.inj e2).1.symm, (Prod.mk.inj e1).1.symm, m', m, Or.inr ⟨hm', hm⟩⟩
  left := eventually_polygonLink_add u i k hc.pos hc.lt_one
  right := eventually_polygonLink_add u i l hc.pos' hc.lt_one'

/-- **Double points of nearly general polygons.**  If the polygons of a nearly general family are
disjoint but no link, then they have exactly one double point, and it is removed by every motion
of the exceptional vertex out of its plane. -/
theorem IsNearlyGeneral.exists_hasCrossing [DecidableEq ι] (h : IsNearlyGeneral u x) (hN : 5 ≤ N)
    (hdis : ∀ i j, i ≠ j → ∀ s t, polygonLink u i s ≠ polygonLink u j t)
    (hnot : ¬AreDisjointCircles (polygonLink u)) {v : ℂ × ℝ}
    (hv : ∀ a b c, a ≠ x → b ≠ x → c ≠ x → a ≠ b → a ≠ c → b ≠ c →
      vol (u a) (u b) (u c) (u x) = 0 → vol (u a) (u b) (u c) (u x + v) ≠ 0) :
    ∃ i s t a b, HasCrossing (polygonLink u) i s t a b ∧ LinearIndependent ℝ ![a, b,
      polygonLink (Pi.single x v) i s - polygonLink (Pi.single x v) i t] := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpi := Real.pi_pos
  have key : ∀ {i : ι} {k l : ℤ} {r r' : ℝ},
      EdgesCross u (i, (k : ZMod N)) (i, (l : ZMod N)) r r' →
      (x = (i, (k : ZMod N)) ∨ x = next (i, (k : ZMod N))) →
      ∃ i s t a b, HasCrossing (polygonLink u) i s t a b ∧ LinearIndependent ℝ ![a, b,
        polygonLink (Pi.single x v) i s - polygonLink (Pi.single x v) i t] := by
    intro i k l r r' hc hx
    have hli := h.linearIndependent hN hc hx hv
    refine ⟨i, _, _, _, _, h.hasCrossing hN hc hx hli, ?_⟩
    obtain ⟨ρ, hρ, hρv⟩ : ∃ ρ : ℝ, ρ ≠ 0 ∧
        polygonLink (Pi.single x v) i ((k + r) / N * (2 * π)) -
          polygonLink (Pi.single x v) i ((l + r') / N * (2 * π)) = ρ • v := by
      rw [polygonLink_edge _ i k hc.pos.le hc.lt_one.le, polygonLink_edge _ i l hc.pos'.le
        hc.lt_one'.le, lineMap_apply_module, lineMap_apply_module]
      have hen := (next_ne hN (i, (k : ZMod N))).1
      change ∃ ρ : ℝ, ρ ≠ 0 ∧ (1 - r) • (Pi.single x v : ι × ZMod N → ℂ × ℝ) (i, (k : ZMod N)) +
        r • (Pi.single x v : ι × ZMod N → ℂ × ℝ) (next (i, (k : ZMod N))) -
          ((1 - r') • (Pi.single x v : ι × ZMod N → ℂ × ℝ) (i, (l : ZMod N)) +
        r' • (Pi.single x v : ι × ZMod N → ℂ × ℝ) (next (i, (l : ZMod N)))) = ρ • v
      rcases hx with rfl | rfl
      · refine ⟨1 - r, (sub_pos.2 hc.lt_one).ne', ?_⟩
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hen.symm, Pi.single_eq_of_ne hc.ne.symm,
          Pi.single_eq_of_ne hc.ne_next.symm]
        module
      · refine ⟨r, hc.pos.ne', ?_⟩
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hen, Pi.single_eq_of_ne hc.next_ne.symm,
          Pi.single_eq_of_ne hc.next_ne_next.symm]
        module
    rw [hρv]
    have := hli.units_smul ![Units.mk0 (N / (2 * π)) (by positivity),
      Units.mk0 (N / (2 * π)) (by positivity), Units.mk0 ρ hρ]
    convert this using 1
    funext i
    fin_cases i <;> rfl
  rw [AreDisjointCircles] at hnot
  push Not at hnot
  obtain ⟨i, j, s, t, he, hst⟩ := hnot
  by_cases hij : i = j
  · subst hij
    have hst := hst rfl
    obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := N) s
    obtain ⟨l, r', h0', h1', rfl⟩ := exists_edge_right (N := N) t
    rw [polygonLink_edge u i k h0 h1.le, polygonLink_edge u i l h0' h1'.le] at he
    rcases h.meet_cases hN (e := (i, (k : ZMod N))) (f := (i, (l : ZMod N))) h0 h1 h0' h1' he
      with ⟨hkl, hr⟩ | ⟨hc, hx | hx⟩
    · obtain ⟨m, hm⟩ := exists_eq_add_of_cast_eq (Prod.mk.inj hkl).2 r
      rw [← hr] at hst
      exact absurd (by linarith) (hst m)
    · exact key hc hx
    · exact key hc.symm hx
  · exact absurd he (hdis i j hij s t)

/-- Polygons with vertices in general position form a link. -/
theorem InGeneralPosition.areDisjointCircles (h : InGeneralPosition u) (hN : 5 ≤ N) :
    AreDisjointCircles (polygonLink u) := by
  intro i j s t he
  obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := N) s
  obtain ⟨l, r', h0', h1', rfl⟩ := exists_edge_right (N := N) t
  rw [polygonLink_edge u i k h0 h1.le, polygonLink_edge u j l h0' h1'.le] at he
  have hx : IsNearlyGeneral u (i, (k : ZMod N)) :=
    ⟨fun a b c d _ _ _ _ => h a b c d, fun a b c _ _ _ ha hb hc _ _ _ hab hac hbc _ _ _ h0 =>
      absurd h0 (h a b c _ hab hac ha hbc hb hc)⟩
  rcases hx.meet_cases hN (e := (i, (k : ZMod N))) (f := (j, (l : ZMod N))) h0 h1 h0' h1' he
    with ⟨hkl, rfl⟩ | ⟨hc, -⟩
  · obtain ⟨m, hm⟩ := exists_eq_add_of_cast_eq (Prod.mk.inj hkl).2 r
    exact ⟨(Prod.mk.inj hkl).1, m, by linarith⟩
  · exact absurd hc.vol_eq_zero.1 (h _ _ _ _ hc.next_ne hc.next_ne_next
      (next_ne hN _).1.symm (next_ne hN _).1 hc.ne.symm hc.ne_next.symm)

/-- **Moving one vertex.**  If a vertex of a family of polygons in general position moves straight
to a good new place and different components stay disjoint, then the links before and after the
move are related. -/
theorem InGeneralPosition.areRelated_update [Finite ι] [DecidableEq ι] {w : ι × ZMod N → ℂ × ℝ}
    (hw : InGeneralPosition w) (hN : 5 ≤ N) {y : ℂ × ℝ}
    (hy : InGeneralPosition (Function.update w x y))
    (hgood : ∀ t ∈ Icc (0 : ℝ) 1,
      IsNearlyGeneral (Function.update w x ((1 - t) • w x + t • y)) x)
    (hdis : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j → ∀ s s',
      polygonLink (Function.update w x ((1 - t) • w x + t • y)) i s ≠
        polygonLink (Function.update w x ((1 - t) • w x + t • y)) j s') :
    AreRelated (polygonLink w) (polygonLink (Function.update w x y)) := by
  have hupd : ∀ t : ℝ, Function.update w x ((1 - t) • w x + t • y) =
      fun z => w z + t • (Pi.single x (y - w x) : ι × ZMod N → ℂ × ℝ) z := fun t => by
    funext z
    by_cases hz : z = x
    · subst hz
      rw [Function.update_self, Pi.single_eq_same]
      module
    · rw [Function.update_of_ne hz, Pi.single_eq_of_ne hz, smul_zero, add_zero]
  have hpath : ∀ t : ℝ,
      (fun i θ => polygonLink w i θ + t • polygonLink (Pi.single x (y - w x)) i θ) =
        polygonLink (Function.update w x ((1 - t) • w x + t • y)) := fun t => by
    funext i θ
    rw [hupd, polygonLink_add_smul]
  have h1 := hpath 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h1
  rw [← h1]
  refine areRelated_of_motion (by simp [Module.finrank_prod, Complex.finrank_real_complex])
    (arePolygons_polygonLink w) (arePolygons_polygonLink _) (fun t ht => ?_) (fun t ht => ?_)
    (hw.areDisjointCircles hN) (by rw [h1]; exact hy.areDisjointCircles hN)
  · rw [hpath] at ht ⊢
    exact ⟨N, inferInstance, _, ht, Homeomorph.refl _, Homeomorph.IsotopicB.refl _, fun _ _ => rfl⟩
  · rw [hpath]
    by_cases hl : AreDisjointCircles (polygonLink (Function.update w x ((1 - t) • w x + t • y)))
    · exact Or.inl hl
    · refine Or.inr ((hgood t ht).exists_hasCrossing hN (hdis t ht) hl ?_)
      intro a b c ha hb hc hab hac hbc h0
      rw [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc,
        Function.update_self] at h0 ⊢
      have h2 := hw a b c x hab hac ha hbc hb hc
      have e : (1 - t) • w x + t • y + (y - w x) = (-t) • w x + (t + 1) • y := by module
      rw [vol_combo _ _ _ _ _ (by ring)] at h0
      rw [e, vol_combo _ _ _ _ _ (by ring)]
      intro h3
      exact h2 (by linear_combination (t + 1) * h0 - t * h3)

end Checks.LinkHomotopyMoves
