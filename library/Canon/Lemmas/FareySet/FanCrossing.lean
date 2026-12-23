/-
Simple pairs crossing the edges at a fixed cusp.
-/
import Canon.Lemmas.FareySet.EnclosingLoop

/-!
# Simple pairs and the edges around a fixed cusp

Let `g` fix the cusp `o` and let `{o, u}` be an edge. A pair which crosses this edge and reaches
as far as the next translate `g u`, or starts at the previous one, crosses its translate by `g`.
So a simple pair crosses no two neighbouring translates of an edge at `o`, and one which crosses
`{o, u}` does not end at a neighbouring translate of `u`.

## Main results

* `FareySet.IdealTriangulation.not_crosses_translate`: no two neighbouring edges of a fan.
* `FareySet.IdealTriangulation.smul_notMem_of_crosses`: no end next to a crossed edge.
-/

open Set

namespace FareySet

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C] [IsFareyAction G C]

namespace IdealTriangulation

variable {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  (T : IdealTriangulation G p cusp ι)

include T in
/-- In the order cut at `o`, a pair between whose ends lie all the translates of an edge at `o`
under the powers of `g` would cross infinitely many edges. -/
theorem false_of_forall_between [LinearOrder C] {g : G} {o u a b : C} (hbot : ∀ c : C, o ≤ c)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c))
    (hg : g • o = o) (hu : g • u ≠ u) (he : T.IsEdge s(o, u))
    (hao : o < a) (h : ∀ n : ℕ, a < g ^ n • u ∧ g ^ n • u < b) : False := by
  have hfix : ∀ n : ℕ, g ^ n • o = o := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hg, ih]
  have hinj : ∀ m n : ℕ, m ≤ n → g ^ m • u = g ^ n • u → m = n := fun m n hmn e => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [pow_add, mul_smul, smul_left_cancel_iff] at e
    by_contra hk
    have hk1 := IsFareyAction.eq_one_of_smul_eq (g ^ k) o u he.ne (hfix k) e.symm
    have := IsFareyAction.eq_one_of_pow_eq_one (C := C) g k (fun e0 => hk (by omega)) hk1
    exact hu (by rw [this, one_smul])
  refine (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => s(o, g ^ n • u))
    (fun m n e => ?_) fun n => ?_) (T.finite_crosses s(a, b))
  · have e' : g ^ m • u = g ^ n • u := by
      rcases Sym2.eq_iff.1 e with ⟨-, h1⟩ | ⟨h1, h2⟩
      exacts [h1, h2.trans h1]
    exact (le_total m n).elim (fun h => hinj m n h e') fun h => (hinj n m h e'.symm).symm
  · refine ⟨?_, ?_⟩
    · have := (T.isEdge_map_smul_iff (g ^ n)).2 he
      rwa [Sym2.map_mk, hfix] at this
    · obtain ⟨h1, h2⟩ := h n
      have := hbot a
      have := hbot b
      rw [crosses_iff]
      simp only [hL]
      grind

include T in
/-- A pair around `u` which reaches `g u`, or starts at `g⁻¹ u`, crosses its translate. -/
theorem crosses_translate_of_between [LinearOrder C] {g : G} {o u a b : C}
    (hbot : ∀ c : C, o ≤ c)
    (hL : ∀ a c d : C, SBtw.sbtw a c d ↔ (a < c ∧ c < d) ∨ (c < d ∧ d < a) ∨ (d < a ∧ a < c))
    (hg : g • o = o) (hu : u < g • u) (he : T.IsEdge s(o, u)) (ha : a < u) (hb : u < b)
    (hao : o < a) (h : g • u ≤ b ∨ g • a = u) :
    Crosses s(a, b) (Sym2.map (fun c => g • c) s(a, b)) := by
  have hg' : g⁻¹ • o = o := inv_smul_eq_iff.2 hg.symm
  have hlt := fun x y => lt_iff_smul_lt_smul hbot hL hg x y
  have hlt' := fun x y => lt_iff_smul_lt_smul hbot hL hg' x y
  have hgab : g • a < b := by
    rcases h with h | h
    · exact ((hlt _ _).1 ha).trans_le h
    · exact h ▸ hb
  have hbb : b < g • b := by
    by_contra hcon
    rw [not_lt] at hcon
    refine T.false_of_forall_between hbot hL hg hu.ne' he (a := a) (b := b) hao fun n => ?_
    have h1 : u ≤ g ^ n • u ∧ g ^ n • u < b := by
      induction n with
      | zero => simpa using hb
      | succ n ih =>
        rw [pow_succ', mul_smul]
        refine ⟨hu.le.trans ?_, ((hlt _ _).1 ih.2).trans_le hcon⟩
        rcases ih.1.eq_or_lt with e | e
        · rw [← e]
        · exact ((hlt _ _).1 e).le
    exact ⟨ha.trans_le h1.1, h1.2⟩
  have haa : a < g • a := by
    by_contra hcon
    rw [not_lt] at hcon
    have hu' : g⁻¹ • u < u := by simpa using (hlt' _ _).1 hu
    have ha' : a ≤ g⁻¹ • a := by
      rcases hcon.eq_or_lt with e | e
      · exact (eq_inv_smul_iff.2 e).le
      · simpa using ((hlt' _ _).1 e).le
    have h1 : ∀ n : ℕ, a < g⁻¹ ^ n • u ∧ g⁻¹ ^ n • u ≤ u := fun n => by
      induction n with
      | zero => simpa using ha
      | succ n ih =>
        rw [pow_succ', mul_smul]
        refine ⟨ha'.trans_lt ((hlt' _ _).1 ih.1), le_trans ?_ hu'.le⟩
        rcases ih.2.eq_or_lt with e | e
        · rw [e]
        · exact ((hlt' _ _).1 e).le
    exact T.false_of_forall_between hbot hL hg' hu'.ne he (a := a) (b := b) hao fun n =>
      ⟨(h1 n).1, (h1 n).2.trans_lt hb⟩
  rw [Sym2.map_mk, crosses_iff]
  simp only [hL]
  grind

include T in
/-- A simple pair crossing `{o, u}` neither crosses `{o, g u}` nor ends at `g u` or `g⁻¹ u`. -/
theorem false_of_crosses_fan {g : G} {o u : C} {s : Sym2 C} (hg : g • o = o) (hu : g • u ≠ u)
    (he : T.IsEdge s(o, u)) (hs : IsSimplePair G s) (hc : Crosses s s(o, u))
    (h : Crosses s s(o, g • u) ∨ g • u ∈ s ∨ g⁻¹ • u ∈ s) : False := by
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw o
  induction s using Sym2.ind with
  | _ x y =>
  wlog hxy : x < y generalizing x y
  · rcases (le_of_not_gt hxy).eq_or_lt with e | e
    · exact hs.1 (Sym2.mk_isDiag_iff.2 e.symm)
    · refine this y x ?_ ?_ ?_ e <;> rw [Sym2.eq_swap] <;> assumption
  have hx := hbot x
  have hy := hbot y
  have hu0 := hbot u
  have hgu0 := hbot (g • u)
  have hou : o ≠ u := he.ne
  obtain ⟨hxu, huy, hox⟩ : x < u ∧ u < y ∧ o < x := by
    rw [crosses_iff] at hc
    simp only [hL] at hc
    grind
  rcases lt_or_gt_of_ne hu with hlt | hlt
  · -- the translate comes before: use the inverse
    have hg' : g⁻¹ • o = o := inv_smul_eq_iff.2 hg.symm
    have hlt' := fun a b => lt_iff_smul_lt_smul hbot hL hg' a b
    have hu' : u < g⁻¹ • u := by simpa using (hlt' _ _).1 hlt
    rcases h with h | h | h
    · have hgu' : x < g • u ∧ g • u < y := by
        rw [crosses_iff] at h
        simp only [hL] at h
        grind
      have he' : T.IsEdge s(o, g • u) := by
        have := (T.isEdge_map_smul_iff g).2 he
        rwa [Sym2.map_mk, hg] at this
      exact hs.2 g⁻¹ (T.crosses_translate_of_between hbot hL hg' (u := g • u)
        (by simpa using hlt) he' hgu'.1 hgu'.2 hox (Or.inl (by simpa using huy.le)))
    · refine hs.2 g⁻¹ (T.crosses_translate_of_between hbot hL hg' hu' he hxu huy hox ?_)
      rcases Sym2.mem_iff.1 h with e | e
      · exact Or.inr (by rw [← e, inv_smul_smul])
      · exact absurd (e ▸ hlt) (lt_asymm huy)
    · refine hs.2 g⁻¹ (T.crosses_translate_of_between hbot hL hg' hu' he hxu huy hox ?_)
      rcases Sym2.mem_iff.1 h with e | e
      · exact absurd (e ▸ hu') (lt_asymm hxu)
      · exact Or.inl e.le
  · refine hs.2 g (T.crosses_translate_of_between hbot hL hg hlt he hxu huy hox ?_)
    have hu' : g⁻¹ • u < u := by
      simpa using (lt_iff_smul_lt_smul hbot hL (inv_smul_eq_iff.2 hg.symm) _ _).1 hlt
    rcases h with h | h | h
    · rw [crosses_iff] at h
      simp only [hL] at h
      grind
    · rcases Sym2.mem_iff.1 h with e | e
      · exact absurd (e ▸ hlt) (lt_asymm hxu)
      · exact Or.inl e.le
    · rcases Sym2.mem_iff.1 h with e | e
      · exact Or.inr (by rw [← e, smul_inv_smul])
      · exact absurd (e ▸ hu') (lt_asymm huy)

include T in
/-- **No simple pair crosses two neighbouring translates of an edge at a fixed cusp.** -/
theorem not_crosses_translate {g : G} {o u : C} {s : Sym2 C} (hg : g • o = o) (hu : g • u ≠ u)
    (he : T.IsEdge s(o, u)) (hs : IsSimplePair G s) (hc : Crosses s s(o, u)) :
    ¬ Crosses s s(o, g • u) :=
  fun h => T.false_of_crosses_fan hg hu he hs hc (Or.inl h)

include T in
/-- **A simple pair crossing an edge at a fixed cusp does not end next to it.** -/
theorem smul_notMem_of_crosses {g : G} {o u : C} {s : Sym2 C} (hg : g • o = o) (hu : g • u ≠ u)
    (he : T.IsEdge s(o, u)) (hs : IsSimplePair G s) (hc : Crosses s s(o, u)) :
    g • u ∉ s ∧ g⁻¹ • u ∉ s :=
  ⟨fun h => T.false_of_crosses_fan hg hu he hs hc (Or.inr (Or.inl h)),
    fun h => T.false_of_crosses_fan hg hu he hs hc (Or.inr (Or.inr h))⟩

end IdealTriangulation

end FareySet
