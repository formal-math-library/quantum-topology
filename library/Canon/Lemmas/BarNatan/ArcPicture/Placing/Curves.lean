/-
Curves made of arcs that are joined at seams.
-/
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Theta

/-!
# Curves made of arcs that are joined at seams

## Main results

* `BarNatan.isArc_curveUnion`, `BarNatan.isJordanCurve_curveUnion`, `BarNatan.disjoint_curveUnion`:
  arcs that are joined at common ends form disjoint arcs and closed curves.
-/

open Set Jordan

noncomputable section

namespace BarNatan

variable {Z : Type} {a b : Z → Z} (ha : Function.Involutive a) (hb : Function.Involutive b)
  {m : Z → ℂ} {A : Z → Set ℂ}

/-- The curve through the end `z`: the union of the arcs of its class. -/
def curveUnion (A : Z → Set ℂ) (z : Z) : Set ℂ :=
  ⋃ w ∈ {w | curveSetoid ha hb z w}, A w

/- the arc at `z` joins the marks of `z` and `a z`; the seams join equal marks; a mark lies on no
other arcs, and different arcs meet only in marks -/
variable (hA : ∀ z, IsArc (A z) (m z) (m (a z))) (haA : ∀ z, A (a z) = A z)
  (hmb : ∀ z, m (b z) = m z) (hmA : ∀ z w, m z ∈ A w → w = z ∨ w = a z ∨ w = b z ∨ w = a (b z))
  (hd : ∀ z w, w = z ∨ w = a z ∨ A z ∩ A w ⊆ range m)

include ha hb hmb hmA hd in
/-- Different arcs meet only at seams. -/
theorem exists_seam_of_mem_inter {p q : Z} (hpq : q ≠ p) (hpq' : q ≠ a p) {y : ℂ} (hy : y ∈ A p)
    (hy' : y ∈ A q) : ∃ u, (u = p ∨ u = a p) ∧ (b u = q ∨ b u = a q) ∧ m u = y := by
  obtain ⟨v, rfl⟩ := ((hd p q).resolve_left hpq).resolve_left hpq' ⟨hy, hy'⟩
  have hpv := hmA v p hy
  have hqv := hmA v q hy'
  have h₁ {w : Z} (h : p = w ∨ p = a w) : w = p ∨ w = a p := by
    rcases h with rfl | rfl
    exacts [.inl rfl, .inr (ha w).symm]
  have h₂ {w : Z} (h : q = w ∨ q = a w) : w = q ∨ w = a q := by
    rcases h with rfl | rfl
    exacts [.inl rfl, .inr (ha w).symm]
  have h₃ {w : Z} (h : p = w ∨ p = a w) (h' : q = w ∨ q = a w) : False := by
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    exacts [hpq rfl, hpq' rfl, hpq' (ha _).symm, hpq rfl]
  rw [← or_assoc] at hpv hqv
  rcases hpv with hp | hp
  · exact ⟨v, h₁ hp, h₂ (hqv.resolve_left (h₃ hp)), rfl⟩
  · exact ⟨b v, h₁ hp, (hb v).symm ▸ h₂ (hqv.resolve_right (h₃ hp)), hmb v⟩

include ha hb hA hmb hmA hd in
/-- A chain of arcs without repetitions is an arc. -/
theorem isArc_chain {x : ℕ → Z} (hx : ∀ j, x (j + 1) = a (b (x j))) {N : ℕ}
    (h₁ : ∀ i j, i < j → j ≤ N → x i ≠ x j)
    (h₂ : ∀ i j, i ≤ N → j ≤ N → i ≠ j → b (x i) ≠ x j) {n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    IsArc (⋃ j < n, A (x (j + 1))) (m (x 0)) (m (x n)) := by
  have hax (j) : a (x (j + 1)) = b (x j) := by rw [hx, ha]
  have harc (j) : IsArc (A (x (j + 1))) (m (x j)) (m (x (j + 1))) := by
    have := hA (x (j + 1))
    rw [hax, hmb] at this
    exact this.symm
  induction n, hn using Nat.le_induction with
  | base => simpa using harc 0
  | succ n hn ih =>
    have h₃ : ⋃ j < n + 1, A (x (j + 1)) = (⋃ j < n, A (x (j + 1))) ∪ A (x (n + 1)) :=
      biUnion_lt_succ _ _
    rw [h₃]
    refine (ih (by omega)).union (harc n) (Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨(ih (by omega)).right_mem, (harc n).left_mem⟩))
    rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨u, hu, hu', rfl⟩ := exists_seam_of_mem_inter ha hb hmb hmA hd
      (h₁ (j + 1) (n + 1) (by omega) hnN).symm (by
        rw [hax]
        exact (h₂ j (n + 1) (by omega) hnN (by omega)).symm) hy hy'
    rw [hax] at hu hu'
    rcases hu with rfl | rfl <;> rcases hu' with hu' | hu'
    · exact absurd hu' (h₂ (j + 1) (n + 1) (by omega) hnN (by omega))
    · rw [hb.injective hu', mem_singleton_iff]
    · rw [hb] at hu'
      exact absurd hu' (h₁ j (n + 1) (by omega) hnN)
    · rw [hb] at hu'
      exact absurd hu'.symm (h₂ n j (by omega) (by omega) (by omega))

/-- The curve through an end is found by following it: it is the union of the arcs of a set of ends
that is closed under both involutions. -/
theorem curveUnion_eq {z : Z} {U : Set ℂ} {S : Set Z} (hz : z ∈ S) (hSa : ∀ w ∈ S, a w ∈ S)
    (hSb : ∀ w ∈ S, b w ∈ S) [Finite Z] (hSU : ∀ w ∈ S, A w ⊆ U) (hU : U ⊆ curveUnion ha hb A z) :
    curveUnion ha hb A z = U := by
  refine Subset.antisymm (iUnion₂_subset fun w hw => hSU w ?_) hU
  have := curveSetoid_eq_of_forall ha hb (· ∈ S) (fun w => propext ⟨fun h => ha w ▸ hSa _ h, hSa w⟩)
    (fun w => propext ⟨fun h => hb w ▸ hSb _ h, hSb w⟩) hw
  exact this.mp hz

/-- The curve through an end contains the arcs of its class. -/
theorem subset_curveUnion {z w : Z} (h : curveSetoid ha hb z w) : A w ⊆ curveUnion ha hb A z :=
  subset_biUnion_of_mem (u := A) h

include hA haA hmb hmA hd

/-- The curve through a free end is an arc to the other free end. -/
theorem isArc_curveUnion [Fintype Z] [DecidableEq Z] {z : Z} (hz : b z = z) :
    IsArc (curveUnion ha hb A z) (m z) (m (through a b z)) := by
  obtain ⟨t, ht, h, hR, hmin⟩ := through_eq_pow ha hb hz
  let φ := throughPerm ha hb
  let x (j : ℕ) : Z := (φ ^ j) z
  have hx (j) : x (j + 1) = a (b (x j)) := by
    change (φ ^ (j + 1)) z = _
    rw [pow_succ', Equiv.Perm.mul_apply]
    rfl
  have hxt : through a b z = x t := h
  have hR' : b (x t) = x t := hR
  have hne : x t ≠ z := hxt ▸ through_ne ha hb (fun y hy => (hA y).ne (by rw [hy])) hz
  have hadd (i j : ℕ) : x (i + j) = (φ ^ i) (x j) := by
    change (φ ^ (i + j)) z = _
    rw [pow_add, Equiv.Perm.mul_apply]
  have hb' {i : ℕ} (hi : i ≤ t) : b (x i) = x (2 * t - i) := by
    have := throughPerm_pow_return ha hb hR (Nat.sub_le t i)
    rw [Nat.sub_sub_self hi] at this
    rw [show 2 * t - i = t - i + t by omega, hadd]
    exact this.symm
  have h2t : x (2 * t) = z := (hb' (Nat.zero_le t)).symm.trans hz
  have hper {s : ℕ} (hs : 0 < s) (hst : s < 2 * t) : x s ≠ z := fun e => by
    have key {s : ℕ} (hs : 0 < s) (hst : s < t) (e : x s = z) : False :=
      hmin s hs hst (show b (x s) = x s by rw [e, hz])
    rcases lt_trichotomy s t with h' | rfl | h'
    · exact key hs h' e
    · exact hne e
    · refine key (s := 2 * t - s) (by omega) (by omega) ?_
      rw [← h2t, ← Nat.sub_add_cancel hst.le, hadd (2 * t - s) s, e, Nat.add_sub_cancel]
  have hinj {i j : ℕ} (hij : i < j) (hj : j < i + 2 * t) : x i ≠ x j := fun e => by
    rw [← Nat.add_sub_of_le hij.le, hadd] at e
    exact hper (s := j - i) (by omega) (by omega) ((φ ^ i).injective e).symm
  have harc := isArc_chain ha hb hA hmb hmA hd hx (N := t) (fun i j hij hj => hinj hij (by omega))
    (fun i j hi hj hij => by
      rw [hb' hi]
      exact (hinj (by omega) (by omega)).symm) ht le_rfl
  have hax (j) : a (x (j + 1)) = b (x j) := by rw [hx, ha]
  have hU {j : ℕ} (hj : j < t) : A (x (j + 1)) ⊆ ⋃ j < t, A (x (j + 1)) :=
    subset_biUnion_of_mem (u := fun j => A (x (j + 1))) hj
  have hbU {j : ℕ} (hj : j ≤ t) : A (b (x j)) ⊆ ⋃ j < t, A (x (j + 1)) := by
    rcases hj.lt_or_eq with hj | rfl
    · rw [← haA, ← hx]
      exact hU hj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      rw [hR']
      exact hU (Nat.lt_succ_self i)
  have hcu : curveUnion ha hb A z = ⋃ j < t, A (x (j + 1)) := by
    refine curveUnion_eq ha hb (S := {w | ∃ j ≤ t, w = x j ∨ w = b (x j)}) ⟨0, ht.le, .inl rfl⟩
      ?_ ?_ ?_ ?_
    · rintro _ ⟨j, hj, rfl | rfl⟩
      · rcases j with - | j
        · exact ⟨1, ht, .inl (by rw [hx]; exact congrArg a hz.symm)⟩
        · exact ⟨j, by omega, .inr (hax j)⟩
      · rcases hj.lt_or_eq with hj | rfl
        · exact ⟨j + 1, hj, .inl (hx j).symm⟩
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
          exact ⟨i, by omega, .inr (by rw [hR']; exact hax i)⟩
    · rintro _ ⟨j, hj, rfl | rfl⟩
      exacts [⟨j, hj, .inr rfl⟩, ⟨j, hj, .inl (hb _)⟩]
    · rintro _ ⟨j, hj, rfl | rfl⟩
      · rcases j with - | j
        · exact (congrArg A hz).superset.trans (hbU (Nat.zero_le t))
        · exact hU (by omega)
      · exact hbU hj
    · exact iUnion₂_subset fun j _ => subset_curveUnion ha hb (.inl ⟨(j + 1 : ℕ), by
        rw [zpow_natCast]⟩)
  rw [hxt, hcu]
  exact harc

/-- A curve without free ends is closed. -/
theorem isJordanCurve_curveUnion [Finite Z] {z : Z} (hz : ∀ w, curveSetoid ha hb z w → b w ≠ w) :
    IsJordanCurve (curveUnion ha hb A z) := by
  let φ := throughPerm ha hb
  let x (j : ℕ) : Z := φ^[j] z
  have hx (j) : x (j + 1) = a (b (x j)) := Function.iterate_succ_apply' φ j z
  have hax (j) : a (x (j + 1)) = b (x j) := by rw [hx, ha]
  have hmem (j) : curveSetoid ha hb z (x j) := .inl ⟨(j : ℕ), by
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
  have hbx (d) : ∀ i, b (x i) ≠ x (i + d) := by
    induction d using Nat.twoStepInduction with
    | zero => exact fun i => hz _ (hmem i)
    | one => exact fun i e => (hA (b (x i))).ne (by rw [← hx, e])
    | more d ih _ =>
      intro i e
      refine ih (i + 1) ?_
      rw [hx, e, show i + (d + 2) = i + 1 + d + 1 by omega, hax, hb]
  have hb' (i j) : b (x i) ≠ x j := fun e => by
    rcases le_total i j with h | h
    · exact hbx (j - i) i (by rw [e, Nat.add_sub_of_le h])
    · exact hbx (i - j) j (by rw [← e, hb, Nat.add_sub_of_le h])
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one.2
    (Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts z))
  have hxN : x (N + 1) = z := hN ▸ Function.iterate_minimalPeriod
  have hinj (i j) (hij : i < j) (hj : j ≤ N) : x i ≠ x j := fun e => hij.ne
    (Function.iterate_injOn_Iio_minimalPeriod (f := φ) (x := z) (mem_Iio.2 (by omega))
      (mem_Iio.2 (by omega)) e)
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (hA z).ne ((hmb z).symm.trans (congrArg m ((hax 0).symm.trans (congrArg a hxN))))
  have harc := isArc_chain ha hb hA hmb hmA hd hx hinj (fun i j _ _ _ => hb' i j) hN0 le_rfl
  have hlast : IsArc (A (x (N + 1))) (m (x N)) (m (x 0)) := by
    have := hA (x (N + 1))
    rw [hax, hmb] at this
    exact hxN ▸ this.symm
  have hcu : curveUnion ha hb A z = ⋃ j < N + 1, A (x (j + 1)) := by
    have hU {j : ℕ} (hj : j < N + 1) : A (x (j + 1)) ⊆ ⋃ j < N + 1, A (x (j + 1)) :=
      subset_biUnion_of_mem (u := fun j => A (x (j + 1))) hj
    refine curveUnion_eq ha hb (S := {w | ∃ j < N + 1, w = x (j + 1) ∨ w = b (x j)})
      ⟨N, N.lt_succ_self, .inl hxN.symm⟩ ?_ ?_ ?_ ?_
    · rintro _ ⟨j, hj, rfl | rfl⟩
      exacts [⟨j, hj, .inr (hax j)⟩, ⟨j, hj, .inl (hx j).symm⟩]
    · rintro _ ⟨j, hj, rfl | rfl⟩
      · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
        · exact ⟨j + 1, by omega, .inr rfl⟩
        · exact ⟨0, by omega, .inr (congrArg b hxN)⟩
      · rcases j with - | j
        · exact ⟨N, N.lt_succ_self, .inl ((hb _).trans hxN.symm)⟩
        · exact ⟨j, by omega, .inl (hb _)⟩
    · rintro _ ⟨j, hj, rfl | rfl⟩
      · exact hU hj
      · rw [← haA, ← hx]
        exact hU hj
    · exact iUnion₂_subset fun j _ => subset_curveUnion ha hb (hmem _)
  rw [hcu, biUnion_lt_succ (fun j => A (x (j + 1)))]
  refine harc.isJordanCurve_union hlast (Subset.antisymm ?_ ?_)
  · rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨u, hu, hu', rfl⟩ := exists_seam_of_mem_inter ha hb hmb hmA hd
      (hxN ▸ hinj 0 (j + 1) j.succ_pos hj) (hax j ▸ (hb' j (N + 1)).symm) hy hy'
    rw [hax] at hu hu'
    rcases hu with rfl | rfl <;> rcases hu' with hu' | hu'
    · exact absurd hu' (hb' _ _)
    · exact .inr (congrArg m (hb.injective hu'))
    · exact .inl ((hmb _).trans (congrArg m (((hb _).symm.trans hu').trans hxN)))
    · exact absurd ((hb _).symm.trans hu').symm (hb' _ _)
  · rintro y (rfl | rfl)
    exacts [⟨harc.left_mem, hlast.right_mem⟩, ⟨harc.right_mem, hlast.left_mem⟩]

include ha hb hmb hmA hd in
omit hA haA in
/-- Different curves are disjoint. -/
theorem disjoint_curveUnion {z w : Z} (h : ¬ curveSetoid ha hb z w) :
    Disjoint (curveUnion ha hb A z) (curveUnion ha hb A w) := by
  refine disjoint_left.2 fun y hy hy' => h ?_
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy'
  have ha' (w) : curveSetoid ha hb w (a w) := curveSetoid_apply_arc ha hb w
  refine Setoid.trans' _ (Setoid.trans' _ hp ?_) (Setoid.symm' _ hq)
  by_cases h₁ : q = p
  · exact h₁ ▸ Setoid.refl' _ _
  by_cases h₂ : q = a p
  · exact h₂ ▸ ha' p
  obtain ⟨u, hu, hu', -⟩ := exists_seam_of_mem_inter ha hb hmb hmA hd h₁ h₂ hyp hyq
  have hpu : curveSetoid ha hb p u := by
    rcases hu with rfl | rfl
    exacts [Setoid.refl' _ _, ha' p]
  have hqu : curveSetoid ha hb q (b u) := by
    rcases hu' with hu' | hu'
    exacts [hu' ▸ Setoid.refl' _ _, hu' ▸ ha' q]
  exact Setoid.trans' _ (Setoid.trans' _ hpu (curveSetoid_apply_seam ha hb u)) (Setoid.symm' _ hqu)

end BarNatan
