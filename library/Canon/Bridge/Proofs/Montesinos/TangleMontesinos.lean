/-
Colourings of the diagrams of Montesinos links by involutions.
-/
import Canon.Bridge.Proofs.Montesinos.TangleRow
import Canon.Knot.Montesinos

/-!
# Colourings of Montesinos diagrams

A colouring of `Diagram.montesinosOfRat e r`, all denominators being at least `2`, is the same as
the colours `t j` and `t j * h` of the two left ends of its `k` rational tangles, subject to
`(t j * t (j + 1)) ^ αⱼ = h ^ βⱼ` for `rⱼ = βⱼ/αⱼ`, where `t k = h ^ e * t 0`.  These colours sit
at fixed slots, so the correspondence is natural.

## Main definition

* `Diagram.IsMontesinosTuple`: the conditions on the colours of the left ends.

## Main results

* `Diagram.fraction_continuedFraction_eq`: the value of a continued fraction of a rational number.
* `Diagram.exists_montesinosEndSlots`: slots that carry the left ends, for every colouring.
-/

noncomputable section

namespace Diagram

open Sum (inl inr)
open Canon (InvolutionClass)

/-! ### The value of the continued fraction -/

/-- Partial quotients of a fraction in lowest terms have the value of the fraction, and with all
signs changed the opposite value, up to a common sign. -/
theorem fraction_partialQuotients_sign : ∀ (n p q : ℕ), q < n → Nat.Coprime p q →
    ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      fraction ((partialQuotients n p q).map fun a : ℕ => σ * a) = (ε * (σ * p), ε * q)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, p, q, h, hc => by
    intro σ hσ
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    unfold partialQuotients
    by_cases hq : q = 0
    · subst hq
      have hp : p = 1 := by simpa using hc
      exact ⟨σ, hσ, by simp [fraction, hp, hσσ]⟩
    · have hlt : p % q < q := Nat.mod_lt _ (Nat.pos_of_ne_zero hq)
      have hc' : Nat.Coprime q (p % q) := by
        unfold Nat.Coprime at hc ⊢
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hc
      obtain ⟨ε, hε, ih⟩ := fraction_partialQuotients_sign n q (p % q) (by omega) hc' σ hσ
      refine ⟨ε * σ, by rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num, ?_⟩
      simp only [hq, if_false, List.map_cons, fraction, ih]
      have hpq : ((p : ℕ) : ℤ) = ((p / q : ℕ) : ℤ) * q + ((p % q : ℕ) : ℤ) := by
        exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod p q).symm :
          p = p / q * q + p % q)
      refine Prod.ext ?_ ?_
      · show σ * ((p / q : ℕ) : ℤ) * (ε * (σ * q)) + ε * ((p % q : ℕ) : ℤ) = ε * σ * (σ * p)
        rw [hpq]
        linear_combination (-ε * ((p % q : ℕ) : ℤ)) * hσσ
      · show ε * (σ * q) = ε * σ * q
        ring

/-- The continued fraction of a rational number has its numerator and denominator as value, up
to one common sign. -/
theorem fraction_continuedFraction_eq (x : ℚ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      fraction (continuedFraction x) = (ε * x.num, ε * x.den) := by
  obtain ⟨σ, hσ, hn, hcf⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * x.num.natAbs = x.num ∧
      continuedFraction x =
        (partialQuotients (x.den + 1) x.num.natAbs x.den).map fun a : ℕ => σ * a := by
    by_cases h : 0 ≤ x
    · exact ⟨1, .inl rfl, by rw [one_mul, Int.natAbs_of_nonneg (Rat.num_nonneg.2 h)],
        by simp [continuedFraction, h]⟩
    · have hn : x.num < 0 := Rat.num_neg.2 (not_le.1 h)
      exact ⟨-1, .inr rfl, by omega, by simp [continuedFraction, h]⟩
  obtain ⟨ε, hε, he⟩ := fraction_partialQuotients_sign (x.den + 1) x.num.natAbs x.den
    (Nat.lt_succ_self _) x.reduced σ hσ
  exact ⟨ε, hε, by rw [hcf, he, hn]⟩

/-- The continued fraction of a fraction with denominator at least `2` has a value that is neither
`0` nor `∞`. -/
theorem fraction_continuedFraction_ne_zero {x : ℚ} (hx : 2 ≤ x.den) :
    (fraction (continuedFraction x)).1 ≠ 0 ∧ (fraction (continuedFraction x)).2 ≠ 0 := by
  obtain ⟨ε, hε, he⟩ := fraction_continuedFraction_eq x
  have hn : x.num ≠ 0 := fun h => by
    rw [Rat.num_eq_zero] at h
    subst h
    simp at hx
  rw [he]
  rcases hε with rfl | rfl <;> simp [hn]

/-! ### The tuples -/

variable {G : Type*} [Group G]

/-- Colours of the left ends of the tangles of a Montesinos diagram: `t j` above, `t j * h` below,
with the relation of each tangle and `t k = h ^ e * t 0` for the band. -/
structure IsMontesinosTuple (M : InvolutionClass G) (e : ℤ) (r : List ℚ) (t : ℕ → G) (h : G) :
    Prop where
  mem : ∀ j < r.length, t j ∈ M.carrier ∧ t j * h ∈ M.carrier
  closing : t r.length = h ^ e * t 0
  relation : ∀ j (hj : j < r.length), (t j * t (j + 1)) ^ (r[j].den : ℤ) = h ^ r[j].num

/-- Raising to a power and to its opposite give the same relations. -/
theorem zpow_eq_zpow_sign {a b : G} {m n ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    a ^ (ε * m) = b ^ (ε * n) ↔ a ^ m = b ^ n := by
  rcases hε with rfl | rfl <;> simp

namespace IsMontesinosTuple

variable {M : InvolutionClass G} {e : ℤ} {r : List ℚ} {t : ℕ → G} {h : G}

/-- A power of `h` times a left colour is in the class. -/
theorem zpow_mul_mem (ht : IsMontesinosTuple M e r t h) {j : ℕ} (hj : j < r.length) (k : ℤ) :
    h ^ k * t j ∈ M.carrier := by
  obtain ⟨h1, h2⟩ := ht.mem j hj
  have hcj : h * t j ∈ M.carrier := by
    have := M.conj_mem' h2 h1
    rwa [← mul_assoc (t j) (t j) h, M.mul_self _ h1, one_mul] at this
  exact (reflection_mem M h1 hcj k).2

end IsMontesinosTuple

/-- Fixed slots of the diagram of a Montesinos link carry the left ends of its tangles: every
colouring gives a tuple there, is determined by it and generated by it, and every tuple occurs. -/
theorem exists_montesinosEndSlots (e : ℤ) (r : List ℚ) (hr0 : r ≠ [])
    (hr : ∀ x ∈ r, 2 ≤ x.den) :
    ∃ a b : Fin r.length →
        Fin (montesinosOfRat e r).numCrossings × Fin 4,
      (montesinosOfRat e r).toUnoriented.numFreeCircles = 0 ∧
      (∀ {H : Type} [Group H] (M : InvolutionClass H)
        (C : (montesinosOfRat e r).toUnoriented.Colouring M),
        (∃ t h, IsMontesinosTuple M e r t h ∧
          (∀ j : Fin r.length, C.slot (a j) = t j ∧ C.slot (b j) = t j * h) ∧
          Set.range C.slot ⊆
            (Subgroup.closure (Set.range (C.slot ∘ a) ∪ Set.range (C.slot ∘ b)) : Set H)) ∧
        ∀ C' : (montesinosOfRat e r).toUnoriented.Colouring M,
          (∀ j, C'.slot (a j) = C.slot (a j) ∧ C'.slot (b j) = C.slot (b j)) → C' = C) ∧
      ∀ {H : Type} [Group H] (M : InvolutionClass H) (t : ℕ → H) (h : H),
        IsMontesinosTuple M e r t h →
        ∃ C : (montesinosOfRat e r).toUnoriented.Colouring M,
          ∀ j : Fin r.length, C.slot (a j) = t j ∧ C.slot (b j) = t j * h := by
  set l := r.map continuedFraction ++ [[e]] with hl
  have hk : 0 < r.length := List.length_pos_iff.2 hr0
  have hlen : l.length = r.length + 1 := by simp [hl]
  have hget : ∀ (j : Fin l.length) (hj : (j : ℕ) < r.length), l[j] = continuedFraction r[(j:ℕ)] := by
    intro j hj
    show l[(j : ℕ)] = _
    simp [hl, List.getElem_append_left, hj]
  have hband : ∀ j : Fin l.length, (j : ℕ) = r.length → l[j] = [e] := by
    intro j hj
    show l[(j : ℕ)] = _
    simp [hl, hj]
  have hq : ∀ x ∈ l, (fraction x).2 ≠ 0 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (fraction_continuedFraction_ne_zero (hr y hy)).2
    · rw [List.mem_singleton.1 hx]
      simp [fraction]
  have hloops : (montesinosOfRat e r).loops = 0 := by
    obtain ⟨x, r', rfl⟩ := List.exists_cons_of_ne_nil hr0
    exact loops_closedRow (l := r'.map continuedFraction ++ [[e]])
      (fraction_continuedFraction_ne_zero (hr x List.mem_cons_self)).1 hq
  let J : Fin r.length → Fin l.length := fun j => ⟨j, by omega⟩
  have hend : ∀ (j : Fin r.length) (z : Fin 2 ⊕ Fin 2),
      ∃ d, (rationalTangle l[J j]).edge (inr z) = inl d := by
    intro j z
    have hne : (fraction l[J j]).1 ≠ 0 ∧ (fraction l[J j]).2 ≠ 0 := by
      rw [hget (J j) j.2]
      exact fraction_continuedFraction_ne_zero (hr _ (List.getElem_mem _))
    rcases h : (rationalTangle l[J j]).edge (inr z) with d | z'
    · exact ⟨d, rfl⟩
    · rcases (rationalAux_arcs true l[J j]).2 z z' h with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [absurd h' hne.1, absurd h' hne.2]
  choose dart hdart using hend
  let P := numerator (rowTangle l)
  let a : Fin r.length → Fin P.numCrossings × Fin 4 := fun j =>
    P.slotMap.symm (rowDart l (J j) (dart j endNW))
  let b : Fin r.length → Fin P.numCrossings × Fin 4 := fun j =>
    P.slotMap.symm (rowDart l (J j) (dart j endSW))
  refine ⟨a, b, hloops, ?_, ?_⟩
  · intro H _ M C
    -- the row data behind a colouring
    have key : ∀ C : P.toUnoriented.Colouring M, ∃ t h, IsMontesinosTuple M e r t h ∧
        (∀ j : Fin r.length, C.slot (a j) = t j ∧ C.slot (b j) = t j * h) ∧
        ∃ Q cs, IsRowData M l Q cs ∧
          (∀ j d, C.slot (P.slotMap.symm (rowDart l j d)) = cs j (inl d)) ∧
          ∀ j ≤ r.length + 1, (Q j).2 = (Q j).1 * h ∧ (Q j).1 = if j ≤ r.length then t j else t 0 := by
      intro C
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ M.carrier :=
        ⟨_, C.slot_mem (a ⟨0, hk⟩)⟩
      obtain ⟨c, hc, hN, hS, hslot⟩ := exists_tangleColouring_of_numerator C hx₀
      obtain ⟨Q, cs, hd, hcs, f₁, f₂, f₃, f₄⟩ := hc.exists_rowData l
      set h := (Q 0).1 * (Q 0).2 with hh
      have hprod : ∀ j ≤ l.length, (Q j).1 * (Q j).2 = h := by
        intro j
        induction j with
        | zero => exact fun _ => rfl
        | succ j ih =>
          intro hj
          obtain ⟨N, hN'⟩ := exists_isPattern_rationalTangle l[(⟨j, by omega⟩ : Fin l.length)]
          have hspec := (hN'.colours_spec (hd.colouring ⟨j, by omega⟩)).1
          rw [(hd.east _).1, (hd.east _).2, (hd.west _).1, (hd.west _).2] at hspec
          exact hspec.trans (ih (by omega))
      have h2 : ∀ j ≤ l.length, (Q j).2 = (Q j).1 * h := fun j hj => by
        rw [← hprod j hj, ← mul_assoc, M.mul_self _ (hd.mem j hj).1, one_mul]
      have hcyc : (Q (r.length + 1)).1 = (Q 0).1 := by
        rw [← hlen, ← f₃, ← f₁]
        exact hN.symm
      have hrel : ∀ j : Fin l.length,
          ((Q j).1 * (Q (j + 1)).1) ^ (fraction l[j]).2 = h ^ (fraction l[j]).1 := by
        intro j
        obtain ⟨N, hN'⟩ := exists_isPattern_rationalTangle l[j]
        have hspec := (hN'.colours_spec (hd.colouring j)).2.1
        rw [(hd.east _).1, (hd.west _).1, (hd.west _).2, hprod j j.2.le] at hspec
        exact hspec
      refine ⟨fun j => (Q j).1, h, ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩, fun j => ?_, Q, cs, hd,
        fun j d => (hslot _).trans (hcs j d), fun j hj => ⟨h2 j (hlen ▸ hj), ?_⟩⟩
      · exact ⟨(hd.mem j (by omega)).1, h2 j (by omega) ▸ (hd.mem j (by omega)).2⟩
      · have := hrel ⟨r.length, by omega⟩
        rw [hband ⟨r.length, by omega⟩ rfl] at this
        simp only [fraction, mul_one, add_zero, zpow_one] at this
        rw [hcyc] at this
        show (Q r.length).1 = h ^ e * (Q 0).1
        rw [← this, mul_assoc, M.mul_self _ (hd.mem 0 (Nat.zero_le _)).1, mul_one]
      · obtain ⟨ε, hε, hf⟩ := fraction_continuedFraction_eq r[j]
        have := hrel ⟨j, by omega⟩
        rw [hget ⟨j, by omega⟩ hj, hf] at this
        exact (zpow_eq_zpow_sign hε).1 this
      · constructor
        · refine ((hslot _).trans (hcs _ _)).trans ?_
          rw [← hdart j endNW, (hd.colouring (J j)).edge]
          exact (hd.west (J j)).1
        · refine ((hslot _).trans (hcs _ _)).trans ?_
          rw [← hdart j endSW, (hd.colouring (J j)).edge, (hd.west (J j)).2]
          exact h2 j (by omega)
      · split
        · rfl
        · rw [show j = r.length + 1 by omega]
          exact hcyc
    obtain ⟨t, h, ht, hab, Q, cs, hd, hcs, hQ⟩ := key C
    refine ⟨⟨t, h, ht, hab, ?_⟩, fun C' hC' => ?_⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨j, d, hjd⟩ := rowDart_surjective l (P.slotMap x)
      have hx : C.slot x = cs j (inl d) := by
        rw [← hcs, hjd]
        exact congrArg C.slot (P.slotMap.symm_apply_apply x).symm
      set K := Subgroup.closure (Set.range (C.slot ∘ a) ∪ Set.range (C.slot ∘ b))
      have htK : ∀ i < r.length, t i ∈ K ∧ t i * h ∈ K := fun i hi =>
        ⟨(hab ⟨i, hi⟩).1 ▸ Subgroup.subset_closure (Or.inl ⟨⟨i, hi⟩, rfl⟩),
          (hab ⟨i, hi⟩).2 ▸ Subgroup.subset_closure (Or.inr ⟨⟨i, hi⟩, rfl⟩)⟩
      have hhK : h ∈ K := by
        simpa using mul_mem (inv_mem (htK 0 hk).1) (htK 0 hk).2
      have hQK : ∀ i ≤ r.length + 1, (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
        intro i hi
        obtain ⟨e2, e1⟩ := hQ i hi
        have h1 : (Q i).1 ∈ K := by
          rw [e1]
          split
          · rcases eq_or_lt_of_le ‹i ≤ r.length› with rfl | hlt
            · rw [ht.closing]
              exact mul_mem (zpow_mem hhK _) (htK 0 hk).1
            · exact (htK i hlt).1
          · exact (htK 0 hk).1
        exact ⟨h1, e2 ▸ mul_mem h1 hhK⟩
      rw [hx]
      obtain ⟨N, hN⟩ := exists_isPattern_rationalTangle l[j]
      refine (Subgroup.closure_le K).2 ?_ ((hN.colours_spec (hd.colouring j)).2.2.1 (inl d))
      rintro y (rfl | rfl | rfl)
      exacts [(hd.west j).1 ▸ (hQK j (by omega)).1, (hd.west j).2 ▸ (hQK j (by omega)).2,
        (hd.east j).1 ▸ (hQK (j + 1) (by omega)).1]
    · obtain ⟨t', h', ht', hab', Q', cs', hd', hcs', hQ'⟩ := key C'
      have et : ∀ i < r.length, t' i = t i ∧ t' i * h' = t i * h := fun i hi =>
        ⟨((hab' ⟨i, hi⟩).1.symm.trans (hC' ⟨i, hi⟩).1).trans (hab ⟨i, hi⟩).1,
          ((hab' ⟨i, hi⟩).2.symm.trans (hC' ⟨i, hi⟩).2).trans (hab ⟨i, hi⟩).2⟩
      have eh : h' = h := mul_left_cancel (((et 0 hk).1 ▸ rfl : t 0 * h' = t' 0 * h').trans
        (et 0 hk).2)
      have eQ : ∀ i ≤ r.length + 1, Q' i = Q i := by
        intro i hi
        obtain ⟨a2, a1⟩ := hQ i hi
        obtain ⟨b2, b1⟩ := hQ' i hi
        have h1 : (Q' i).1 = (Q i).1 := by
          rw [a1, b1]
          split
          · rcases eq_or_lt_of_le ‹i ≤ r.length› with rfl | hlt
            · rw [ht.closing, ht'.closing, eh, (et 0 hk).1]
            · exact (et i hlt).1
          · exact (et 0 hk).1
        exact Prod.ext h1 (by rw [a2, b2, h1, eh])
      refine Canon.UnorientedDiagram.Colouring.ext (funext fun x => ?_) (funext fun i => ?_)
      · obtain ⟨j, d, hjd⟩ := rowDart_surjective l (P.slotMap x)
        have hj := j.2
        have hcsj : cs' j = cs j := by
          obtain ⟨N, hN⟩ := exists_isPattern_rationalTangle l[j]
          refine (hN.colours_spec (hd.colouring j)).2.2.2 (hd'.colouring j) ?_ ?_ ?_
          · rw [(hd.west j).1, (hd'.west j).1, eQ j (by omega)]
          · rw [(hd.west j).2, (hd'.west j).2, eQ j (by omega)]
          · rw [(hd.east j).1, (hd'.east j).1, eQ (j + 1) (by omega)]
        have hx : P.slotMap.symm (rowDart l j d) = x :=
          (congrArg P.slotMap.symm hjd).trans (P.slotMap.symm_apply_apply x)
        rw [← hx]
        exact ((hcs' j d).trans (by rw [hcsj])).trans (hcs j d).symm
      · have : (montesinosOfRat e r).loops = 0 := hloops
        exact absurd i.2 (by
          show ¬ (i : ℕ) < (montesinosOfRat e r).loops
          omega)
  · intro H _ M t h ht
    let Q : ℕ → H × H := fun j => if j ≤ r.length then (t j, t j * h) else (t 0, t 0 * h)
    have hQmem : ∀ j ≤ r.length + 1, (Q j).1 ∈ M.carrier ∧ (Q j).2 ∈ M.carrier := by
      intro j _
      rcases lt_trichotomy j r.length with hj | hj | hj
      · simpa [Q, hj.le] using ht.mem j hj
      · subst hj
        have h0 := ht.zpow_mul_mem hk e
        simp only [Q, le_refl, if_true, ht.closing]
        refine ⟨h0, ?_⟩
        have hinv : t 0 * h * t 0 = h⁻¹ := (reflection_mem M (ht.mem 0 hk).1 (k := 0)
          (by simpa using ht.zpow_mul_mem hk 1)).1
        have : h ^ e * t 0 * h = h ^ (e - 1) * t 0 := by
          rw [zpow_sub_one, ← hinv]
          simp [mul_assoc, M.mul_self _ (ht.mem 0 hk).1]
        rw [this]
        exact ht.zpow_mul_mem hk _
      · simpa [Q, hj.not_ge] using ht.mem 0 hk
    have hex : ∀ j : Fin l.length, ∃ c : (rationalTangle l[j]).Dart → H,
        IsTangleColouring M (rationalTangle l[j]) c ∧
        c (inr endNW) = (Q j).1 ∧ c (inr endSW) = (Q j).2 ∧
        c (inr endNE) = (Q (j + 1)).1 ∧ c (inr endSE) = (Q (j + 1)).2 := by
      intro j
      have hj := j.2
      obtain ⟨N, hN⟩ := exists_isPattern_rationalTangle l[j]
      obtain ⟨ha, hb⟩ := hQmem j (by omega)
      obtain ⟨hu, hv⟩ := hQmem (j + 1) (by omega)
      refine hN.exists_colouring ha hb hu hv ?_ ?_
      · have key : ∀ i ≤ r.length + 1, (Q i).1 * (Q i).2 = h := fun i hi => by
          have hm := M.mul_self _ (hQmem i hi).1
          by_cases h' : i ≤ r.length <;> simp only [Q, h', if_true, if_false] at hm ⊢ <;>
            rw [← mul_assoc, hm, one_mul]
        rw [key _ (by omega), key _ (by omega)]
      · rcases Nat.lt_or_ge j r.length with hjr | hjr
        · obtain ⟨ε, hε, hf⟩ := fraction_continuedFraction_eq r[(j : ℕ)]
          rw [hget j hjr, hf]
          simp only [Q, hjr.le, if_true, Nat.succ_le_iff.2 hjr, ← mul_assoc,
            M.mul_self _ (ht.mem j hjr).1, one_mul]
          exact (zpow_eq_zpow_sign hε).2 (ht.relation j hjr)
        · have hje : (j : ℕ) = r.length := by omega
          have hm : h ^ e * t 0 * (h ^ e * t 0) = 1 := M.mul_self _ (ht.zpow_mul_mem hk e)
          rw [hband j hje]
          simp only [Q, hje, le_refl, if_true, Nat.not_succ_le_self, if_false, fraction,
            mul_one, add_zero, zpow_one, ← mul_assoc, ht.closing]
          rw [mul_assoc (h ^ e), M.mul_self _ (ht.mem 0 hk).1, mul_one]
          rw [← mul_assoc] at hm
          rw [hm, one_mul]
    choose cs hc hW₁ hW₂ hE₁ hE₂ using hex
    obtain ⟨c, hcc, hcs, f₁, f₂, f₃, f₄⟩ := IsRowData.exists_colouring l (P := Q) (cs := cs)
      ⟨fun j hj => hQmem j (by omega), hc, fun j => ⟨hW₁ j, hW₂ j⟩, fun j => ⟨hE₁ j, hE₂ j⟩⟩
    have hQl : Q l.length = Q 0 := by
      simp [Q, hlen]
    obtain ⟨C, hC⟩ := hcc.exists_colouring_numerator (by rw [f₁, f₃, hQl]) (by rw [f₂, f₄, hQl])
    refine ⟨C, fun j => ⟨?_, ?_⟩⟩
    · refine ((hC _).trans (hcs _ _)).trans ?_
      rw [← hdart j endNW, (hc (J j)).edge, hW₁]
      simp [Q, J, j.2.le]
    · refine ((hC _).trans (hcs _ _)).trans ?_
      rw [← hdart j endSW, (hc (J j)).edge, hW₂]
      simp [Q, J, j.2.le]

end Diagram

end
