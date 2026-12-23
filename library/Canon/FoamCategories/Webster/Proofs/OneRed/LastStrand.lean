/-
A black strand put at either end beside one red strand.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Reverse
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.LastStrandCases

/-!
# A new outer black strand beside one red strand

A black strand is put right of all the others or, by reading from the right, left of them. Past
the diagram that carries the new strand from the left end to the right end the two insertions
agree up to diagrams that factor through violated triples with that strand still at the end.

## Main definitions

* `FloerLinks.Webster.OneRed.addRight`, `FloerLinks.Webster.OneRed.addLeft`: the insertions.
* `FloerLinks.Webster.OneRed.consTriple`: a triple with a black strand put first.

## Main statements

* `FloerLinks.Webster.OneRed.cycleProd_mul_x_sub_mem`: a dot past a cycle word, up to shorter
  ones.
* `FloerLinks.Webster.OneRed.cycleProd_mul_addLeft_sub_mem`: the insertions agree past the
  long cycle word.
* `FloerLinks.Webster.OneRed.revFlip_cycleProd_mul_e`: cycle words read from the right.
-/

noncomputable section

namespace FloerLinks.Webster.OneRed

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.IsCrossingFamily (strandSpan cycleProd shorterSpan)
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}

section Dots

variable {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}

/-- A crossing passes the dot of a strand to the dot of the strand above, up to dots. -/
theorem exists_tau_mul_x (a p : ℕ) : ∃ q ∈ dotAlgebra P lam ν, tau P lam ν a * x P lam ν p =
    x P lam ν (if p = a then a + 1 else if p = a + 1 then a else p) * tau P lam ν a + q := by
  by_cases h₁ : p = a
  · subst h₁
    exact ⟨_, (tau_mul_x_sub_mem p).1, by rw [if_pos rfl]; abel⟩
  by_cases h₂ : p = a + 1
  · subst h₂
    exact ⟨_, neg_mem (tau_mul_x_sub_mem a).2, by rw [if_neg h₁, if_pos rfl]; abel⟩
  exact ⟨0, zero_mem _, by
    rw [if_neg h₁, if_neg h₂, add_zero]; exact StendhalAlgebra.tau_mul_x P lam h₁ h₂⟩

/-- A dot past a cycle word is the dot of the same strand, up to shorter words. -/
theorem cycleProd_mul_x_sub_mem {n : ℕ} : ∀ {d : ℕ}, d ≤ n → ∀ p,
    cycleProd (tau P lam ν) n d * x P lam ν p -
        x P lam ν (if p = n - d then n else if n - d < p ∧ p ≤ n then p - 1 else p) *
          cycleProd (tau P lam ν) n d ∈
      shorterSpan (dotAlgebra P lam ν) (tau P lam ν) n d
  | 0, _, p => by
    rw [Nat.sub_zero, if_neg (show ¬(n < p ∧ p ≤ n) by omega)]
    split_ifs with h <;> simp [cycleProd, h]
  | d + 1, hd, p => by
    obtain ⟨q, hq, h⟩ := exists_tau_mul_x (P := P) (lam := lam) (ν := ν) (n - 1 - d) p
    set r := if p = n - 1 - d then n - 1 - d + 1 else if p = n - 1 - d + 1 then n - 1 - d else p
      with hr
    have ih := cycleProd_mul_x_sub_mem (Nat.le_of_succ_le hd) r
    rw [show (if r = n - d then n else if n - d < r ∧ r ≤ n then r - 1 else r) =
        if p = n - (d + 1) then n else if n - (d + 1) < p ∧ p ≤ n then p - 1 else p by
      rw [hr]; split_ifs <;> omega] at ih
    set s := x P lam ν (if p = n - (d + 1) then n else
      if n - (d + 1) < p ∧ p ≤ n then p - 1 else p)
    have e : cycleProd (tau P lam ν) n (d + 1) * x P lam ν p -
        s * cycleProd (tau P lam ν) n (d + 1) =
        (cycleProd (tau P lam ν) n d * x P lam ν r - s * cycleProd (tau P lam ν) n d) *
            tau P lam ν (n - 1 - d) + cycleProd (tau P lam ν) n d * q := by
      simp only [cycleProd, mul_assoc, h, mul_add, sub_mul]
      abel
    rw [e]
    refine add_mem ?_ (IsCrossingFamily.cycleSpan_le_shorterSpan (Nat.lt_succ_self d)
      (IsCrossingFamily.cycleProd_mul_mem (isCrossingFamily P lam ν) (Nat.le_of_succ_le hd) hq))
    refine Submodule.mul_induction_on (C := fun y => y * tau P lam ν (n - 1 - d) ∈
        shorterSpan (dotAlgebra P lam ν) (tau P lam ν) n (d + 1)) ih
      (fun b hb w hw => ?_) fun y z hy hz => by rw [add_mul]; exact add_mem hy hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, hl, rfl⟩ := hw
      rw [Set.mem_ofPred_eq] at hl
      rw [mul_assoc, ← (IsCrossingFamily.commute_cycleProd (isCrossingFamily P lam ν)
        (by omega)).eq, ← mul_assoc]
      exact IsCrossingFamily.mul_cycleProd_mem_shorterSpan
        (mul_mem hb (IsCrossingFamily.mem_strandSpan (by omega))) (by omega)
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-- A shorter word on a violated triple factors through a violated triple in which the last strand
stays. -/
theorem mul_e_mem_innerViolated {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ}
    {ν N : I →₀ ℕ} {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p)
    {y : Canon.StendhalAlgebra P Λ N}
    (hy : y ∈ shorterSpan (dotAlgebra P Λ N) (tau P Λ N) (KLR.size ν + m) (KLR.size ν + m))
    {u : Triple N L} (hu : u.IsViolated) : y * e P Λ u ∈ h.innerViolated P := by
  refine Submodule.mul_induction_on (C := fun y => y * e P Λ u ∈ h.innerViolated P) hy
    (fun b hb w hw => ?_) fun y z hy hz => by rw [add_mul]; exact add_mem hy hz
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l, hl, rfl⟩ := hw
    rw [Set.mem_ofPred_eq] at hl
    rw [mul_assoc, cycleProd_mul_e, ← mul_assoc]
    exact Submodule.subset_span ⟨by omega, b, _, _,
      AddsLastStrand.isViolated_cycleTriple h.size_eq hl hu, hb, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, add_mul]; exact add_mem hy hz
  | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hy

end Dots

variable {lam : Fin 1 → I → ℕ} {μ : I →₀ ℕ} {j : I}

/-- One strand more. -/
theorem size_add_single : KLR.size (μ + Finsupp.single j 1) = KLR.size μ + 1 := by
  simp [KLR.size, map_add]

/-- The placement of a black strand right of all the others. -/
abbrev rightPlacement (lam : Fin 1 → I → ℕ) (μ : I →₀ ℕ) (j : I) :
    Placement lam lam μ (μ + Finsupp.single j 1) :=
  Placement.left (m := 0) μ (Finsupp.single j 1) lam

/-- It adds the strand at the right end. -/
def lastStrand (lam : Fin 1 → I → ℕ) (μ : I →₀ ℕ) (j : I) :
    AddsLastStrand (rightPlacement lam μ j) (some j) :=
  addsLastStrandLeft lam μ j

/-- A triple with a black strand put first. -/
def consTriple (j : I) (w : Triple μ 1) : Triple (μ + Finsupp.single j 1) 1 :=
  tripleRev ((lastStrand (fun _ : Fin 1 => (0 : I → ℕ)) μ j).extend (tripleRev w))

/-- Its strands. -/
@[simp]
theorem consTriple_val (w : Triple μ 1) : (consTriple j w).1 = some j :: w.1 := by
  show ((lastStrand (fun _ : Fin 1 => (0 : I → ℕ)) μ j).extend (tripleRev w)).1.reverse = _
  rw [AddsLastStrand.extend_val]
  simp [tripleRev]

/-- A triple with a black strand first is violated. -/
theorem isViolated_consTriple (w : Triple μ 1) : (consTriple j w).IsViolated :=
  ⟨j, w.1, consTriple_val w⟩

/-- Every triple that begins with `j` has it put first. -/
theorem exists_consTriple {u : Triple (μ + Finsupp.single j 1) 1} {l : List (Option I)}
    (hu : u.1 = some j :: l) : ∃ w, consTriple j w = u := by
  obtain ⟨w, hw⟩ := (lastStrand (fun _ : Fin 1 => (0 : I → ℕ)) μ j).exists_extend
    (z := tripleRev u) (by simp [tripleRev, hu])
  exact ⟨tripleRev w, by rw [consTriple, tripleRev_tripleRev, hw, tripleRev_tripleRev]⟩

variable (P lam μ j)

/-- A black strand put right of all the others. -/
def addRight : Canon.StendhalAlgebra P lam μ →ₙₐ[k]
    Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1) :=
  (rightPlacement lam μ j).hom P

/-- A black strand put left of all the others. -/
def addLeft : Canon.StendhalAlgebra P lam μ →ₙₐ[k]
    Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1) :=
  (revFlip (μ + Finsupp.single j 1) P lam).toNonUnitalAlgHom.comp
    ((addRight P lam μ j).comp (revFlip μ P lam).toNonUnitalAlgHom)

variable {P lam μ j}

/-- The left insertion, from the right one. -/
theorem addLeft_apply (b : Canon.StendhalAlgebra P lam μ) :
    addLeft P lam μ j b =
      revFlip (μ + Finsupp.single j 1) P lam (addRight P lam μ j (revFlip μ P lam b)) :=
  rfl

/-- The strand on the right, with idempotents. -/
theorem addRight_e (w : Triple μ 1) : addRight P lam μ j (e P lam w) =
    e P lam ((lastStrand lam μ j).extend w) :=
  (lastStrand lam μ j).hom_e w

/-- The strand on the left, with idempotents. -/
theorem addLeft_e (w : Triple μ 1) :
    addLeft P lam μ j (e P lam w) = e P lam (consTriple j w) := by
  rw [addLeft_apply, revFlip_e, addRight_e, revFlip_e]
  exact congrArg _ (Triple.ext (by
    rw [consTriple_val, show (tripleRev ((lastStrand lam μ j).extend (tripleRev w))).1 =
      ((lastStrand lam μ j).extend (tripleRev w)).1.reverse from rfl,
      AddsLastStrand.extend_val]
    simp [tripleRev]))

/-- The right insertion of one. -/
theorem addRight_one : addRight P lam μ j 1 =
    (rightPlacement lam μ j).unit P :=
  (rightPlacement lam μ j).hom_one P

/-- The left insertion of one. -/
theorem addLeft_one :
    addLeft P lam μ j 1 = ∑ w : Triple μ 1, e P lam (consTriple j w) := by
  rw [← StendhalAlgebra.sum_e P lam, map_sum]
  exact Finset.sum_congr rfl fun w _ => addLeft_e w

/-- The left insertion of one keeps the triples that begin with the strand. -/
theorem addLeft_one_mul_e (w : Triple μ 1) :
    addLeft P lam μ j 1 * e P lam (consTriple j w) = e P lam (consTriple j w) := by
  rw [← addLeft_e, ← map_mul, one_mul]

/-- A dot, with the strand on the left. -/
theorem addLeft_x {a : ℕ} (ha : a < KLR.size μ + 1) :
    addLeft P lam μ j (x P lam μ a) =
      x P lam (μ + Finsupp.single j 1) (a + 1) * addLeft P lam μ j 1 := by
  rw [addLeft_apply, addLeft_apply, map_one, revFlip_x ha,
    show addRight P lam μ j (x P lam μ (KLR.size μ - a)) =
      x P lam _ (KLR.size μ - a) * (rightPlacement lam μ j).unit P from
      (lastStrand lam μ j).hom_x (by omega),
    ← addRight_one, map_mul, revFlip_x (by rw [size_add_single]; omega), size_add_single]
  congr 2
  omega

/-- A crossing, with the strand on the left. -/
theorem addLeft_tau_mul_e {w : Triple μ 1} {l₁ l₂ : List (Option I)} {p q : Option I}
    (hw : w.1 = l₁ ++ p :: q :: l₂) :
    addLeft P lam μ j (tau P lam μ l₁.length * e P lam w) =
      tau P lam (μ + Finsupp.single j 1) (l₁.length + 1) * e P lam (consTriple j w) := by
  set h := lastStrand lam μ j
  have hn := w.length_eq
  simp [hw] at hn
  have hext : (h.extend (tripleRev w)).1 = l₂.reverse ++ q :: p :: (l₁.reverse ++ [some j]) := by
    rw [h.extend_val]
    simp [tripleRev, hw]
  have hcons : tripleRev (h.extend (tripleRev w)) = consTriple j w := Triple.ext (by
    show (h.extend (tripleRev w)).1.reverse = _
    rw [consTriple_val, hext, hw]
    simp)
  rw [addLeft_apply, revFlip_tau_mul_e hw rfl, map_smul, map_smul, map_mul, addRight_e,
    show addRight P lam μ j (tau P lam μ l₂.length) = tau P lam _ l₂.length *
      (rightPlacement lam μ j).unit P from
      h.hom_tau (by omega), mul_assoc, h.unit_mul_e_extend,
    revFlip_tau_mul_e hext (by simp), smul_smul, hcons]
  rcases eq_or_ne p q with rfl | hpq
  · simp
  · simp [hpq, hpq.symm]

/-- The long cycle word takes the strand put first to the end. -/
theorem cycleTriple_consTriple (w : Triple μ 1) :
    cycleTriple (KLR.size μ + 1) (KLR.size μ + 1) (consTriple j w) =
      (lastStrand lam μ j).extend w := by
  have hw := w.length_eq
  refine Triple.ext ?_
  rw [cycleTriple_split (KLR.size μ + 1) (consTriple j w) [] w.1 [] (some j) (by simp) hw
    (by simp), AddsLastStrand.extend_val]
  simp

/-- The long cycle word on a triple with the strand put first. -/
theorem cycleProd_mul_e_consTriple (w : Triple μ 1) :
    cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1) *
        e P lam (consTriple j w) =
      e P lam ((lastStrand lam μ j).extend w) *
        cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1) := by
  rw [cycleProd_mul_e, cycleTriple_consTriple (lam := lam)]

/-- **The insertions agree past the long cycle word.** -/
theorem cycleProd_mul_addLeft_sub_mem (b : Canon.StendhalAlgebra P lam μ) (w : Triple μ 1) :
    (cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1) *
          addLeft P lam μ j b -
        addRight P lam μ j b *
          cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1)) *
      e P lam (consTriple j w) ∈ (lastStrand lam μ j).innerViolated P := by
  set h := lastStrand lam μ j
  set W := cycleProd (tau P lam (μ + Finsupp.single j 1)) (KLR.size μ + 1) (KLR.size μ + 1) with hW
  have hone : ∀ w, (rightPlacement lam μ j).unit P *
      (W * e P lam (consTriple j w)) = W * e P lam (consTriple j w) := fun w => by
    rw [hW, cycleProd_mul_e_consTriple, ← mul_assoc, h.unit_mul_e_extend]
  have hvanish : ∀ {y : Canon.StendhalAlgebra P lam (μ + Finsupp.single j 1)}, y = 0 →
      y ∈ h.innerViolated P := fun hy => hy ▸ zero_mem _
  induction b using StendhalAlgebra.induction generalizing w with
  | algebraMap c =>
    refine hvanish ?_
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, smul_mul_assoc, sub_mul, mul_assoc W, addLeft_one_mul_e, mul_assoc,
      addRight_one, hone, sub_self, smul_zero]
  | e v =>
    refine hvanish ?_
    rw [addLeft_e, addRight_e, hW, cycleProd_mul_e_consTriple, sub_self, zero_mul]
  | x a =>
    rcases lt_or_ge a (KLR.size μ + 1) with ha | ha
    · rw [addLeft_x ha, sub_mul, mul_assoc, mul_assoc, addLeft_one_mul_e, ← mul_assoc,
        show addRight P lam μ j (x P lam μ a) = x P lam _ a *
          (rightPlacement lam μ j).unit P from h.hom_x ha,
        mul_assoc _ W, mul_assoc _ _ (W * _), hone, ← mul_assoc, ← sub_mul]
      refine mul_e_mem_innerViolated h ?_ (isViolated_consTriple w)
      have := cycleProd_mul_x_sub_mem (P := P) (lam := lam) (ν := μ + Finsupp.single j 1)
        (le_refl (KLR.size μ + 1)) (a + 1)
      rwa [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel] at this
    · simp [StendhalAlgebra.x_out P lam ha]
  | tau a =>
    rcases lt_or_ge (a + 1) (KLR.size μ + 1) with ha | ha
    · obtain ⟨l₁, l₂, p, q, hw, rfl⟩ := w.exists_split₂ ha
      rw [sub_mul, mul_assoc W, ← addLeft_e, ← map_mul, addLeft_tau_mul_e hw, addLeft_e,
        ← mul_assoc, mul_assoc _ W,
        show addRight P lam μ j (tau P lam μ l₁.length) = tau P lam _ l₁.length *
          (rightPlacement lam μ j).unit P from h.hom_tau ha,
        mul_assoc _ _ (W * _), hone, ← mul_assoc, ← sub_mul]
      exact mul_e_mem_innerViolated h (IsCrossingFamily.cycleProd_mul_crossing_sub_mem
        (isCrossingFamily P lam _) (a := l₁.length) (by omega)) (isViolated_consTriple w)
    · simp [StendhalAlgebra.tau_out P lam ha]
  | add a b ha hb =>
    rw [map_add, map_add, mul_add, add_mul, add_sub_add_comm, add_mul]
    exact add_mem (ha w) (hb w)
  | mul a b ha hb =>
    have ha1 : (W * addLeft P lam μ j a - addRight P lam μ j a * W) * addLeft P lam μ j 1 ∈
        h.innerViolated P := by
      rw [addLeft_one, Finset.mul_sum]
      exact sum_mem fun v _ => ha v
    have e : (W * addLeft P lam μ j (a * b) - addRight P lam μ j (a * b) * W) *
        e P lam (consTriple j w) =
        1 * ((W * addLeft P lam μ j a - addRight P lam μ j a * W) * addLeft P lam μ j 1) *
            (addLeft P lam μ j b * e P lam (consTriple j w)) +
          addRight P lam μ j a * ((W * addLeft P lam μ j b - addRight P lam μ j b * W) *
            e P lam (consTriple j w)) * 1 := by
      rw [show addLeft P lam μ j 1 = addLeft P lam μ j 1 from rfl, one_mul, mul_one,
        ← mul_assoc (_ * addLeft P lam μ j 1), mul_assoc _ (addLeft P lam μ j 1), ← map_mul,
        one_mul, map_mul, map_mul]
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [e]
    exact add_mem (h.mul_mem_innerViolated ha1 (one_mem _) _)
      (h.mul_mem_innerViolated (hb w) (h.hom_mem_strandSpan le_rfl (by
        rw [strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩]; trivial)) 1)

/-- Cycle words read from the right, up to a scalar that is not zero. -/
theorem revFlip_cycleProd_mul_e {ν : I →₀ ℕ} : ∀ {d : ℕ}, d ≤ KLR.size ν → ∀ z : Triple ν 1,
    ∃ ε : k, ε ≠ 0 ∧
      revFlip ν P lam (cycleProd (tau P lam ν) (KLR.size ν) d * e P lam z) =
        ε • (cycleProd (tauFromRight P lam ν (KLR.size ν)) (KLR.size ν) d *
          e P lam (tripleRev z))
  | 0, _, z => ⟨1, one_ne_zero, by simp [cycleProd]⟩
  | d + 1, hd, z => by
    obtain ⟨l₁, l₂, p, q, hz, ha⟩ :=
      z.exists_split₂ (a := KLR.size ν - 1 - d) (by omega)
    obtain ⟨ε, hε, he⟩ := revFlip_cycleProd_mul_e (ν := ν) (d := d) (by omega)
      (z.swap (KLR.size ν - 1 - d))
    have hlen := z.length_eq
    simp [hz] at hlen
    have hswap : tripleRev (z.swap (KLR.size ν - 1 - d)) = (tripleRev z).swap d := Triple.ext (by
      rw [Triple.swap_val_append (tripleRev_val_append hz)
          (by rw [List.length_reverse]; omega),
        tripleRev_val_append (Triple.swap_val_append hz ha)])
    refine ⟨ε * if p = q then -1 else 1, mul_ne_zero hε (by split_ifs <;> simp), ?_⟩
    rw [cycleProd, mul_assoc, ← mul_tau_mul_e, map_mul, he, revFlip_tau_mul_e hz ha,
      smul_mul_smul_comm,
      show l₂.length = d by omega, hswap, cycleProd, tauFromRight,
      IsCrossingFamily.reverseFamily,
      if_pos (show KLR.size ν - 1 - d ≤ KLR.size ν - 1 by omega),
      show KLR.size ν - 1 - (KLR.size ν - 1 - d) = d by omega]
    rw [mul_tau_mul_e]
    simp only [mul_assoc]

end FloerLinks.Webster.OneRed

end
