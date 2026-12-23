import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.MarkedLoop
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitRing

/-!
# A kink with commutator loops, and two half turns, traded for a meridian pair

A stabilisation whose new strand runs a loop of commutators is removed at the cost of a new
strand framed `0` around the last one and a ring framed `0` around that strand. So two half turns
of two strands of one component are removed at the same cost. The pure braids that carry the new
strands link no two of the old ones.

## Main results

* `Canon.BraidGroup.exists_closureClass_destab_loop`: the kink.
* `Canon.BraidGroup.exists_closureClass_shift`: two half turns.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The permutation of a generator to the power `±1`. -/
theorem toPerm_natGen_zpow_of_eq {e : ℤ} (he : e = 1 ∨ e = -1) :
    toPerm (natGen (n + 2) n ^ e) =
      Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
  rcases he with rfl | rfl <;> simp [toPerm_natGen _ n.lt_succ_self] <;> rfl

/-- A conjugate of the last crossing used once is removed. -/
theorem closureClass_conj_stab (A W : BraidGroup (n + 1)) {e : ℤ} (he : e = 1 ∨ e = -1)
    (f : Fin (n + 1) → ℤ) {η : ℤ} (hη : f (toPerm A (Fin.last n)) = η) :
    closureClass (inclusion (n + 1).le_succ A * natGen (n + 2) n ^ e *
        (inclusion (n + 1).le_succ A)⁻¹ * inclusion (n + 1).le_succ W) (Fin.snoc f η) =
      closureClass W f := by
  obtain ⟨o, ho⟩ : ∃ o : Bool, ∀ β : BraidGroup (n + 1),
      stabilization n.succ_pos β o = inclusion (n + 1).le_succ β * natGen (n + 2) n ^ e := by
    rcases he with rfl | rfl
    · exact ⟨true, fun β => by simp [stabilization, natGen_of_lt (show n < n + 2 - 1 by omega)]⟩
    · exact ⟨false, fun β => by simp [stabilization, natGen_of_lt (show n < n + 2 - 1 by omega)]⟩
  rw [← closureClass_conj W A f, ← closureClass_stabilization _ (f ∘ toPerm A) o, ho,
    ← closureClass_conj _ (inclusion (n + 1).le_succ A * natGen (n + 2) n ^ e) (Fin.snoc f η)]
  congr 1
  · simp [map_mul]; group
  · funext p
    rw [Function.comp_apply, map_mul, Equiv.Perm.mul_apply, toPerm_natGen_zpow_of_eq he]
    induction p using Fin.lastCases with
    | last => rw [Equiv.swap_apply_right, toPerm_inclusion_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]; rfl
    | cast p =>
      rcases eq_or_ne p (Fin.last n) with rfl | hp
      · rw [Equiv.swap_apply_left, toPerm_inclusion_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact hη.symm
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hp (Fin.castSucc_injective _ h))
          (Fin.castSucc_ne_last p), toPerm_inclusion_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc]
        rfl

/-- A pure braid that links no two of the first strands. -/
def UnlinksFirst {N : ℕ} (m : ℕ) (P : BraidGroup N) : Prop :=
  toPerm P = 1 ∧ ∀ a b : Fin N, (a : ℕ) < m → (b : ℕ) < m → crossingCount P id s(a, b) = 0

/-- A product of two braids unlinking the first strands unlinks them. -/
theorem UnlinksFirst.mul {N m : ℕ} {P Q : BraidGroup N} (hP : UnlinksFirst m P)
    (hQ : UnlinksFirst m Q) : UnlinksFirst m (P * Q) :=
  ⟨by rw [map_mul, hP.1, hQ.1, one_mul], fun a b ha hb => by
    rw [crossingCount_mul_of_pure hP.1, hP.2 a b ha hb, hQ.2 a b ha hb, add_zero]⟩

/-- The inverse of a braid unlinking the first strands unlinks them. -/
theorem UnlinksFirst.inv {N m : ℕ} {P : BraidGroup N} (hP : UnlinksFirst m P) :
    UnlinksFirst m P⁻¹ :=
  ⟨by rw [map_inv, hP.1, inv_one], fun a b ha hb => by
    have := crossingCount_coe_inv (⟨P, hP.1⟩ : pureBraidGroup N) id s(a, b)
    rwa [Subgroup.coe_inv, hP.2 a b ha hb, neg_zero] at this⟩

/-- The loops of the last strand link none of the others. -/
theorem unlinksFirst_lift_lastLoop {m : ℕ} (hm : m ≤ n) (u : FreeGroup (Fin n)) :
    UnlinksFirst m (FreeGroup.lift (lastLoop n) u) := by
  refine ⟨toPerm_lift_lastLoop u, fun a b ha hb => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a' : Fin n, a'.castSucc = a := ⟨⟨a, by omega⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : Fin n, b'.castSucc = b := ⟨⟨b, by omega⟩, rfl⟩
  exact (crossingCount_lift_lastLoop u).2 a b

/-- A braid unlinking the first strands still does with one strand added. -/
theorem UnlinksFirst.inclusion {N m : ℕ} {P : BraidGroup N} (hP : UnlinksFirst m P) (hm : m ≤ N) :
    UnlinksFirst m (BraidGroup.inclusion N.le_succ P) := by
  refine ⟨toPerm_inclusion _ _ hP.1, fun a b ha hb => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a' : Fin N, a'.castSucc = a := ⟨⟨a, by omega⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : Fin N, b'.castSucc = b := ⟨⟨b, by omega⟩, rfl⟩
  rw [crossingCount_inclusion, Function.id_comp]
  exact (crossingCount_comp P id (Fin.castSucc_injective N) s(a, b)).trans (hP.2 a b ha hb)

section Kink

variable {G : Type*} [Group G] {a r t : G}

/-- Under two braid relations and one commutation the conjugate of `a` by `r t` is `t` conjugated
by the inverse of `a r`. -/
private theorem conj_conj_of_braid (har : a * r * a = r * a * r) (hrt : r * t * r = t * r * t)
    (hat : Commute a t) :
    (r * t)⁻¹ * a * (r * t) = a * r * t * (a * r)⁻¹ := by
  have h₁ : r⁻¹ * a * r = a * r * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc r⁻¹ * a * r * a = r⁻¹ * (a * r * a) := by group
      _ = a * r := by rw [har]; group
  have h₂ : t⁻¹ * r * t = r * t * r⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc t⁻¹ * r * t * r = t⁻¹ * (r * t * r) := by group
      _ = r * t := by rw [hrt]; group
  have hat' : t⁻¹ * a = a * t⁻¹ := hat.inv_right.eq.symm
  have hat'' : a⁻¹ * t = t * a⁻¹ := hat.inv_left.eq
  calc (r * t)⁻¹ * a * (r * t) = t⁻¹ * (r⁻¹ * a * r) * t := by group
    _ = (t⁻¹ * a) * r * (a⁻¹ * t) := by rw [h₁]; group
    _ = a * (t⁻¹ * r * t) * a⁻¹ := by rw [hat', hat'']; group
    _ = _ := by rw [h₂]; group

/-- If `r` and `t` braid, conjugation by `r t` takes `t` to `r`. -/
private theorem conj_of_braid (hrt : r * t * r = t * r * t) : (r * t)⁻¹ * t * (r * t) = r := by
  calc (r * t)⁻¹ * t * (r * t) = (r * t)⁻¹ * (t * r * t) := by group
    _ = r := by rw [← hrt]; group

/-- Conjugation by `r t` takes the band twist of `a` and `r` to the full twist `a ^ 2`. -/
private theorem conj_band_of_braid (har : a * r * a = r * a * r) (hat : Commute a t) :
    (r * t)⁻¹ * (a⁻¹ * r ^ 2 * a) * (r * t) = a ^ 2 := by
  have h₁ : a⁻¹ * r * a = r * a * r⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc a⁻¹ * r * a * r = a⁻¹ * (r * a * r) := by group
      _ = r * a := by rw [← har]; group
  calc (r * t)⁻¹ * (a⁻¹ * r ^ 2 * a) * (r * t)
      = t⁻¹ * r⁻¹ * ((a⁻¹ * r * a) * (a⁻¹ * r * a)) * r * t := by simp only [pow_two]; group
    _ = t⁻¹ * (a ^ 2) * t := by rw [h₁]; simp only [pow_two]; group
    _ = a ^ 2 := by rw [mul_assoc, (hat.pow_left 2).eq, inv_mul_cancel_left]

end Kink

/-- **A kink with a loop of commutators** is traded for a meridian framed `0` of the last strand
and a ring framed `0` around it. -/
theorem exists_closureClass_destab_loop {c : FreeGroup (Fin (n + 1))}
    (hc : c ∈ commutator (FreeGroup (Fin (n + 1)))) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ P : BraidGroup (n + 3), UnlinksFirst (n + 1) P ∧
      ∀ (X : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ),
        closureClass (inclusion (n + 1).le_succ X * FreeGroup.lift (lastLoop (n + 1)) c *
            natGen (n + 2) n ^ e) (Fin.snoc φ (φ (Fin.last n))) =
          closureClass (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X) * P)
            (Fin.snoc (Fin.snoc φ 0) 0) := by
  set T := (natGen (n + 3) (n + 1) ^ 2)⁻¹ with hT
  set M := natGen (n + 3) n ^ 2 with hM
  set O := outerLoop (n + 1) c with hO
  have hMu : UnlinksFirst (n + 1) M := by
    have : UnlinksFirst (n + 1) (FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.of (Fin.last n))) :=
      unlinksFirst_lift_lastLoop le_rfl _
    rw [FreeGroup.lift_apply_of, lastLoop_of_succ_eq (k := Fin.last n) rfl] at this
    have := this.inclusion (by omega)
    simp only [Fin.val_last] at this
    rwa [map_pow, inclusion_natGen _ (show n < n + 1 + 1 - 1 by omega)] at this
  have hTu : UnlinksFirst (n + 1) T := by
    have : UnlinksFirst (n + 1)
        (FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.of (Fin.last (n + 1)))) :=
      unlinksFirst_lift_lastLoop (by omega) _
    rw [FreeGroup.lift_apply_of, lastLoop_of_succ_eq (k := Fin.last (n + 1)) rfl] at this
    exact this.inv
  have hOu : UnlinksFirst (n + 1) O := by
    rw [hO, outerLoop_eq_lift]
    exact unlinksFirst_lift_lastLoop (by omega) _
  refine ⟨if e = 1 then T * O * M else O * T * M, ?_, fun X φ => ?_⟩
  · split_ifs
    · exact (hTu.mul hOu).mul hMu
    · exact (hOu.mul hTu).mul hMu
  set h₄ : n + 3 ≤ n + 4 := (n + 3).le_succ
  set a := natGen (n + 4) n with ha
  set r := natGen (n + 4) (n + 1) with hr
  set t := natGen (n + 4) (n + 2) with ht
  set c₀ := inclusion (show n + 1 ≤ n + 4 by omega) X with hc₀
  set W := outerLoop (n + 2) (FreeGroup.map Fin.castSucc c) with hW
  have har : a * r * a = r * a * r := natGen_braid (by omega)
  have hrt : r * t * r = t * r * t := natGen_braid (by omega)
  have hat : Commute a t := commute_natGen (Or.inl le_rfl)
  have hc₀r : Commute c₀ r := inclusion_commute_natGen _ le_rfl X
  have hc₀t : Commute c₀ t := inclusion_commute_natGen _ (by omega) X
  have hrW : Commute r W := natGen_commute_outerLoop (by omega) (fun k => by simp; omega) c
  set φ₁ : Fin (n + 4) → ℤ :=
    Fin.snoc (Fin.snoc (Fin.snoc φ (φ (Fin.last n))) 0) 0 with hφ₁
  -- the ring
  have key : closureClass (inclusion (n + 1).le_succ X * FreeGroup.lift (lastLoop (n + 1)) c *
      natGen (n + 2) n ^ e) (Fin.snoc φ (φ (Fin.last n))) =
        closureClass (a ^ e * c₀ * ((t ^ 2)⁻¹ * r ^ 2) * W) φ₁ := by
    have hring := closureClass_ring (natGen (n + 2) n ^ e * inclusion (n + 1).le_succ X) hc
      (Fin.snoc φ (φ (Fin.last n)))
    rw [map_mul, map_mul, map_zpow, map_zpow, inclusion_natGen _ (by omega),
      inclusion_natGen _ (by omega), inclusion_inclusion, inclusion_inclusion] at hring
    rw [hring, ← closureClass_conj (natGen (n + 2) n ^ e * inclusion (n + 1).le_succ X *
      FreeGroup.lift (lastLoop (n + 1)) c) (natGen (n + 2) n ^ e)]
    congr 1
    · group
    · funext p
      rw [Function.comp_apply, toPerm_natGen_zpow_of_eq he]
      induction p using Fin.lastCases with
      | last => simp
      | cast p =>
        rcases eq_or_ne p (Fin.last n) with rfl | hp
        · simp
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hp (Fin.castSucc_injective _ h))
            (Fin.castSucc_ne_last p)]
  have hpr : toPerm (r ^ 2) = 1 := toPerm_natGen_sq _ _
  have hpt : toPerm (t ^ 2)⁻¹ = 1 := by rw [map_inv, ht, toPerm_natGen_sq, inv_one]
  -- the strand is conjugated to the last position
  set g := r * t with hg
  have hga : g⁻¹ * a * g = a * r * t * (a * r)⁻¹ := conj_conj_of_braid har hrt hat
  have hgt : g⁻¹ * (t ^ 2)⁻¹ * g = inclusion h₄ T := by
    have h := conj_of_braid hrt
    rw [hT, map_inv, map_pow, inclusion_natGen _ (show n + 1 < n + 3 - 1 by omega), ← hr, ← h]
    simp only [hg, pow_two]; group
  have hgM : g⁻¹ * (a⁻¹ * r ^ 2 * a) * g = inclusion h₄ M := by
    rw [conj_band_of_braid har hat, hM, map_pow,
      inclusion_natGen _ (show n < n + 3 - 1 by omega)]
  have hgc : g⁻¹ * c₀ * g = inclusion h₄ (inclusion (n + 2).le_succ
      (inclusion (n + 1).le_succ X)) := by
    rw [mul_assoc, (hc₀r.mul_right hc₀t).eq, inv_mul_cancel_left, inclusion_inclusion,
      inclusion_inclusion]
  have hgW : g⁻¹ * W * g = inclusion h₄ O := by
    have hL : Commute (inclusion (show n + 2 ≤ n + 4 by omega)
        (FreeGroup.lift (lastLoop (n + 1)) c)) t := inclusion_commute_natGen _ le_rfl _
    have hQ : inclusion h₄ O = r * inclusion (show n + 2 ≤ n + 4 by omega)
        (FreeGroup.lift (lastLoop (n + 1)) c) * r⁻¹ := by
      rw [hO, outerLoop_eq_conj, map_mul, map_mul, map_inv,
        inclusion_natGen _ (show n + 1 < n + 3 - 1 by omega), inclusion_inclusion]
    rw [hW, outerLoop_eq_conj, ← outerLoop_eq_lift, ← hO, ← ht,
      show inclusion _ O = inclusion h₄ O from rfl, hQ]
    have h₁ : r⁻¹ * t * r = t * r * t⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      calc r⁻¹ * t * r * t = r⁻¹ * (t * r * t) := by group
        _ = r⁻¹ * (r * t * r) := by rw [hrt]
        _ = t * r := by group
    set L := inclusion (show n + 2 ≤ n + 4 by omega) (FreeGroup.lift (lastLoop (n + 1)) c)
    calc g⁻¹ * (t * (r * L * r⁻¹) * t⁻¹) * g
        = t⁻¹ * (r⁻¹ * t * r) * L * (r⁻¹ * t⁻¹ * r) * t := by rw [hg]; group
      _ = r * t⁻¹ * L * (r⁻¹ * t⁻¹ * r) * t := by rw [h₁]; group
      _ = r * (t⁻¹ * L) * (r⁻¹ * t * r)⁻¹ * t := by group
      _ = r * L * r⁻¹ := by rw [hL.inv_right.eq.symm, h₁]; group
  -- labels
  set f : Fin (n + 3) → ℤ := Fin.snoc (Fin.snoc φ 0) 0 with hf
  have hgφ : φ₁ ∘ toPerm g = Fin.snoc f (φ (Fin.last n)) := by
    funext p
    rw [Function.comp_apply, hg, map_mul, Equiv.Perm.mul_apply, hr, ht,
      toPerm_natGen _ (show n + 1 < n + 3 by omega), toPerm_natGen _ (show n + 2 < n + 3 by omega)]
    induction p using Fin.lastCases with
    | last => simp [hφ₁, Equiv.swap_apply_def, Fin.ext_iff, Fin.snoc]
    | cast p =>
      induction p using Fin.lastCases with
      | last => simp [hφ₁, hf, Equiv.swap_apply_def, Fin.ext_iff, Fin.snoc]
      | cast p =>
        induction p using Fin.lastCases with
        | last => simp [hφ₁, hf, Equiv.swap_apply_def, Fin.ext_iff, Fin.snoc]
        | cast p =>
          rw [Equiv.swap_apply_of_ne_of_ne (x := p.castSucc.castSucc.castSucc)
              (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega)),
            Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
              (Fin.ne_of_val_ne (by simp; omega))]
          simp [hφ₁, hf]
  have har' : inclusion h₄ (natGen (n + 3) n * natGen (n + 3) (n + 1)) = a * r := by
    rw [map_mul, inclusion_natGen _ (show n < n + 3 - 1 by omega),
      inclusion_natGen _ (show n + 1 < n + 3 - 1 by omega)]
  have hA : f (toPerm (natGen (n + 3) n * natGen (n + 3) (n + 1)) (Fin.last (n + 2))) =
      φ (Fin.last n) := by
    rw [map_mul, Equiv.Perm.mul_apply, toPerm_natGen _ (show n + 1 < n + 2 by omega),
      toPerm_natGen _ (show n < n + 2 by omega)]
    simp [hf, Equiv.swap_apply_def, Fin.ext_iff, Fin.snoc]
    rfl
  have hpM : toPerm (inclusion h₄ M) = 1 := toPerm_inclusion _ _ hMu.1
  have hpM' : toPerm M = 1 := hMu.1
  rw [key]
  rcases he with rfl | rfl
  · rw [if_pos rfl, zpow_one,
      show a * c₀ * ((t ^ 2)⁻¹ * r ^ 2) * W = a * c₀ * (t ^ 2)⁻¹ * W * r ^ 2 by
        simp only [mul_assoc]; rw [hrW.pow_left 2 |>.eq],
      closureClass_mul_comm _ hpr, ← closureClass_conj _ g, hgφ,
      show g⁻¹ * (r ^ 2 * (a * c₀ * (t ^ 2)⁻¹ * W)) * g =
          (g⁻¹ * a * g) * (g⁻¹ * (a⁻¹ * r ^ 2 * a) * g) * (g⁻¹ * c₀ * g) *
            (g⁻¹ * (t ^ 2)⁻¹ * g) * (g⁻¹ * W * g) by group,
      hga, hgM, hgc, hgt, hgW, ← har']
    set ιA := inclusion h₄ (natGen (n + 3) n * natGen (n + 3) (n + 1))
    set X' := inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X)
    rw [show ιA * t * ιA⁻¹ * inclusion h₄ M * inclusion h₄ X' * inclusion h₄ T * inclusion h₄ O =
        ιA * natGen (n + 4) (n + 2) ^ (1 : ℤ) * ιA⁻¹ * inclusion h₄ (M * (X' * (T * O))) by
      simp [map_mul, mul_assoc, ht]]
    refine (closureClass_conj_stab _ _ (Or.inl rfl) f hA).trans ?_
    rw [← closureClass_mul_comm _ hpM']
    simp only [mul_assoc]
  · rw [if_neg (by decide), zpow_neg_one]
    have hct : Commute ((t ^ 2)⁻¹) (a⁻¹ * c₀) :=
      ((hat.symm.pow_left 2).inv_left.inv_right).mul_right ((hc₀t.symm.pow_left 2).inv_left)
    rw [show a⁻¹ * c₀ * ((t ^ 2)⁻¹ * r ^ 2) * W = (t ^ 2)⁻¹ * (a⁻¹ * r ^ 2 * c₀ * W) by
        rw [← mul_assoc, ← hct.eq]; simp only [mul_assoc]
        rw [← mul_assoc c₀ (r ^ 2), (hc₀r.pow_right 2).eq, mul_assoc],
      ← closureClass_mul_comm _ hpt, ← closureClass_conj _ g, hgφ,
      show g⁻¹ * (a⁻¹ * r ^ 2 * c₀ * W * (t ^ 2)⁻¹) * g =
          (g⁻¹ * (a⁻¹ * r ^ 2 * a) * g) * (g⁻¹ * a * g)⁻¹ * (g⁻¹ * c₀ * g) *
            (g⁻¹ * W * g) * (g⁻¹ * (t ^ 2)⁻¹ * g) by group,
      hga, hgM, hgc, hgW, hgt, ← har']
    set ιA := inclusion h₄ (natGen (n + 3) n * natGen (n + 3) (n + 1))
    set X' := inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X)
    rw [show inclusion h₄ M * (ιA * t * ιA⁻¹)⁻¹ * inclusion h₄ X' * inclusion h₄ O * inclusion h₄ T =
        inclusion h₄ M * (ιA * natGen (n + 4) (n + 2) ^ (-1 : ℤ) * ιA⁻¹ *
          inclusion h₄ (X' * (O * T))) by simp [map_mul, mul_assoc, ht],
      ← closureClass_mul_comm _ hpM, mul_assoc _ _ (inclusion h₄ M), ← map_mul]
    refine (closureClass_conj_stab _ _ (Or.inr rfl) f hA).trans ?_
    simp only [mul_assoc]

/-- A word with the exponent sums of another differs from it by a commutator. -/
theorem mul_inv_mem_commutator_of_loopExponent {u v : FreeGroup (Fin n)}
    (h : loopExponent u = loopExponent v) : u * v⁻¹ ∈ commutator (FreeGroup (Fin n)) := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact map_eq_map_of_loopExponent_eq Abelianization.of h

/-- **Two half turns** of the last two strands are traded for a meridian pair, whatever braid
carries the last strand back to the one before it. -/
theorem exists_closureClass_shift (Y : BraidGroup (n + 2))
    (hY : toPerm Y (Fin.last (n + 1)) = (Fin.last n).castSucc) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ P : BraidGroup (n + 4), UnlinksFirst (n + 2) P ∧
      ∀ (z : BraidGroup n), toPerm z = 1 → ∀ φ : Fin (n + 2) → ℤ,
        closureClass (Y * natGen (n + 2) n ^ (2 * e) *
            inclusion (show n ≤ n + 2 by omega) z) φ =
          closureClass (inclusion (show n + 2 ≤ n + 4 by omega) Y * P *
            inclusion (show n ≤ n + 4 by omega) z) (Fin.snoc (Fin.snoc φ 0) 0) := by
  set K : Fin (n + 2) := (Fin.last n).castSucc
  set L : Fin (n + 2) := Fin.last (n + 1)
  set x := if e = 1 then FreeGroup.of K
    else (FreeGroup.of L)⁻¹ * (FreeGroup.of K)⁻¹ * FreeGroup.of L with hx
  set w := loopAction Y⁻¹ x with hw
  set c := w * (FreeGroup.of L ^ e)⁻¹ with hc'
  have hc : c ∈ commutator (FreeGroup (Fin (n + 2))) := by
    refine mul_inv_mem_commutator_of_loopExponent (Multiplicative.toAdd.injective (funext ?_))
    intro j
    have := loopExponent_loopAction Y⁻¹ x (toPerm Y j)
    rw [show toPerm Y⁻¹ (toPerm Y j) = j by simp] at this
    rw [hw, this, map_zpow, toAdd_zpow, loopExponent_of]
    have hj : toPerm Y j = K ↔ j = L := by rw [← hY, (toPerm Y).injective.eq_iff]
    have hY' : toPerm Y (Fin.last (n + 1)) = (Fin.last n).castSucc := hY
    rcases he with rfl | rfl <;> by_cases h : j = L <;>
      simp [hx, hj, h, hY', K, L]
  obtain ⟨P, hP, hPX⟩ := exists_closureClass_destab_loop (n := n + 1) hc he
  refine ⟨P, hP, fun z hz φ => ?_⟩
  set z₂ := inclusion (show n ≤ n + 2 by omega) z with hz₂
  set s := natGen (n + 2) n with hs
  set ι := inclusion (n + 2).le_succ with hι
  set t := natGen (n + 3) (n + 1) with ht
  set s₃ := natGen (n + 3) n with hs₃
  have hzp : toPerm z₂ = 1 := toPerm_inclusion _ _ hz
  have hzs : Commute z₂ s := inclusion_commute_natGen _ le_rfl z
  have hsp : toPerm (s ^ (2 * e)) = 1 := toPerm_natGen_zpow_two_mul _ _ _
  have hιs : ι s = s₃ := inclusion_natGen _ (by omega)
  have hzt : Commute (ι z₂) t := by
    rw [hι, hz₂, inclusion_inclusion]
    exact inclusion_commute_natGen _ (by omega) z
  have hbr : s₃ * t * s₃ = t * s₃ * t := natGen_braid (by omega)
  -- two half turns seen from the stabilising strand
  have hloop : s₃ ^ (2 * e) * t ^ (-e) =
      t ^ (-e) * FreeGroup.lift (lastLoop (n + 2)) x := by
    have hK : lastLoop (n + 2) K = s₃⁻¹ * t ^ 2 * s₃ := by
      rw [lastLoop_eq_conj_succ (k := K) (show n + 1 < n + 2 by omega),
        lastLoop_of_succ_eq rfl]
      rfl
    have hL : lastLoop (n + 2) L = t ^ 2 := lastLoop_of_succ_eq rfl
    have h₁ : s₃⁻¹ * t * s₃ = t * s₃ * t⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      calc s₃⁻¹ * t * s₃ * t = s₃⁻¹ * (t * s₃ * t) := by group
        _ = t * s₃ := by rw [← hbr]; group
    have hK' : lastLoop (n + 2) K = t * s₃ ^ 2 * t⁻¹ := by
      rw [hK, show s₃⁻¹ * t ^ 2 * s₃ = (s₃⁻¹ * t * s₃) * (s₃⁻¹ * t * s₃) by
        simp only [pow_two]; group, h₁]
      simp only [pow_two]; group
    rcases he with rfl | rfl
    · rw [hx, if_pos rfl, FreeGroup.lift_apply_of, hK', mul_one, zpow_two]
      simp only [pow_two]; group
    · rw [hx, if_neg (by decide), map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, hL, hK']
      rw [show (2 * -1 : ℤ) = -2 by norm_num, zpow_neg, zpow_two]
      simp only [pow_two]; group
  have hcomm : Commute (ι z₂) (FreeGroup.lift (lastLoop (n + 2)) x) := by
    rw [hι, hz₂, inclusion_inclusion]
    have key : ∀ k : Fin (n + 2), n ≤ (k : ℕ) →
        Commute (inclusion (show n ≤ n + 3 by omega) z) (lastLoop (n + 2) k) := fun k hk =>
      commute_inclusion _ (fun a ha => natGen_commute_lastLoop (by omega) k (by omega) (by omega)) z
    rw [hx]
    split_ifs
    · rw [FreeGroup.lift_apply_of]
      exact key K le_rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact ((key L n.le_succ).inv_right.mul_right (key K le_rfl).inv_right).mul_right
        (key L n.le_succ)
  have hw' : FreeGroup.lift (lastLoop (n + 2)) w =
      FreeGroup.lift (lastLoop (n + 2)) c * t ^ (2 * e) := by
    rw [show w = c * FreeGroup.of L ^ e by rw [hc']; group, map_mul, map_zpow,
      FreeGroup.lift_apply_of, show lastLoop (n + 2) L = t ^ 2 from lastLoop_of_succ_eq rfl,
      ← zpow_natCast, ← zpow_mul]
    norm_num
  calc closureClass (Y * s ^ (2 * e) * z₂) φ
      = closureClass (ι (Y * s ^ (2 * e) * z₂) * t ^ (-e)) (Fin.snoc φ (φ L)) := by
        rcases he with rfl | rfl
        · rw [← closureClass_stabilization _ φ false]
          simp [stabilization, hι, ht, natGen_of_lt (show n + 1 < n + 3 - 1 by omega), L]
        · rw [← closureClass_stabilization _ φ true]
          simp [stabilization, hι, ht, natGen_of_lt (show n + 1 < n + 3 - 1 by omega), L]
    _ = closureClass (ι Y * (s₃ ^ (2 * e) * t ^ (-e)) * ι z₂) (Fin.snoc φ (φ L)) := by
        rw [map_mul, map_mul, map_zpow, hιs, mul_assoc, (hzt.zpow_right _).eq]
        simp only [mul_assoc]
    _ = closureClass (ι Y * t ^ (-e) * (ι z₂ * FreeGroup.lift (lastLoop (n + 2)) x))
          (Fin.snoc φ (φ L)) := by
        rw [hloop, hcomm.eq]
        simp only [mul_assoc]
    _ = closureClass (ι z₂ * (FreeGroup.lift (lastLoop (n + 2)) x * ι Y) * t ^ (-e))
          (Fin.snoc φ (φ L)) := by
        rw [closureClass_mul_comm _ (by
          rw [map_mul, toPerm_lift_lastLoop, hι, toPerm_inclusion _ _ hzp, mul_one])]
        simp only [mul_assoc]
    _ = closureClass (ι (z₂ * Y) * FreeGroup.lift (lastLoop (n + 2)) c * t ^ e)
          (Fin.snoc φ (φ L)) := by
        rw [hι, lift_lastLoop_mul_inclusion, ← hw, map_mul (inclusion _) z₂, hw']
        simp only [mul_assoc, ← zpow_add]
        rw [show 2 * e + -e = e by ring]
    _ = closureClass (inclusion (n + 3).le_succ (ι (z₂ * Y)) * P)
          (Fin.snoc (Fin.snoc φ 0) 0) := hPX (z₂ * Y) φ
    _ = _ := by
        simp only [hι, hz₂, map_mul, inclusion_inclusion]
        rw [mul_assoc, ← closureClass_mul_comm _ (toPerm_inclusion _ z hz)]

end Canon.BraidGroup

end
