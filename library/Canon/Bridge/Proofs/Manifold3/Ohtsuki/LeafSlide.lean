import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.StrandLoop
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPair
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitRing

/-!
# A clasp of a parallel pair

Let `c` be an unknot framed `0` that clasps two parallel strands `a` and `b`, framed `±1` and `0`.
When `a` and `b` run side by side along any loop the class is that of the rest; when one of them
runs along the loop and the other is straight it is the class of the rest with one strand along
the loop, framed as `a`.

## Main results

* `Canon.BraidGroup.closureClass_clasp`: a strand framed `±1` clasping the last one is blown
  down.
* `Canon.BraidGroup.closureClass_claspPair`, `Canon.BraidGroup.closureClass_claspPair_left`,
  `Canon.BraidGroup.closureClass_claspPair_right`: the three classes.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n m : ℕ}

/-- A last strand that is fixed is on no cycle with another strand. -/
theorem not_sameCycle_last {X : BraidGroup (m + 1)} (hX : toPerm X (Fin.last m) = Fin.last m)
    (p : Fin m) : ¬(toPerm X).SameCycle (Fin.last m) p.castSucc := by
  intro h
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  have hfix : ∀ i : ℕ, (toPerm X ^ i) (Fin.last m) = Fin.last m := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hX]
  rw [hfix] at hi
  exact Fin.castSucc_ne_last p hi.symm

/-- The slide changes only the framing number of the neighbour when that is one strand. -/
theorem slideFraming_of_fixes_last {X : BraidGroup (m + 1)}
    (hX : toPerm X (Fin.last m) = Fin.last m) (u : FreeGroup (Fin m)) (φ : Fin m → ℤ) (f η : ℤ) :
    slideFraming X u (Fin.snoc (Fin.snoc φ f) η) = Fin.snoc (Fin.snoc φ (f + η)) η := by
  have hw : loopWinding X u = 1 := DFunLike.congr_fun (g := (1 : FreeGroup (Fin m) →*
    Multiplicative ℤ)) (FreeGroup.ext_hom _ _ fun i => by
      simp [loopWinding, not_sameCycle_last hX i]) u
  funext p
  induction p using Fin.lastCases with
  | last => simp [slideFraming]
  | cast p =>
    induction p using Fin.lastCases with
    | last => simp [slideFraming, hw, Equiv.Perm.SameCycle.refl]
    | cast p => simp [slideFraming, not_sameCycle_last hX p]

/-- A strand framed `η = ±1` that clasps the last one is blown down. -/
theorem closureClass_clasp (X : BraidGroup (m + 1)) (hX : toPerm X (Fin.last m) = Fin.last m)
    (φ : Fin m → ℤ) (f : ℤ) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    closureClass (inclusion (m + 1).le_succ X * natGen (m + 2) m ^ 2)
        (Fin.snoc (Fin.snoc φ f) η) = closureClass X (Fin.snoc φ (f - η)) := by
  rcases hη with rfl | rfl
  · have h := closureClass_pairSlide m X 1 (Fin.snoc (Fin.snoc φ (f - 1)) 1)
    rw [slideFraming_of_fixes_last hX, map_one, map_one, mul_one,
      closureClass_inclusion _ _ (.inl rfl), Fin.snoc_last, sub_add_cancel] at h
    rw [← h]
    norm_cast
  -- slide the stabilised strand over it
  set c := inclusion (show m + 1 ≤ m + 3 by omega) X with hc
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1) with ht
  have hbr : s * t * s = t * s * t := natGen_braid (by omega)
  have hct : Commute c t := inclusion_commute_natGen _ le_rfl X
  set Y := inclusion (m + 1).le_succ X * (natGen (m + 2) m)⁻¹ with hY
  have hXi : inclusion (m + 2).le_succ Y = c * s⁻¹ := by
    rw [hY, map_mul, map_inv, inclusion_natGen _ (by omega), inclusion_inclusion]
  have hYlast : toPerm Y (Fin.last (m + 1)) = (Fin.last m).castSucc := by
    rw [hY, map_mul, map_inv, Equiv.Perm.mul_apply, toPerm_natGen _ m.lt_succ_self,
      Equiv.swap_inv, show (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc from rfl,
      show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl, Equiv.swap_apply_right,
      toPerm_inclusion_castSucc, hX]
  have hcyc : ∀ p, (toPerm Y).SameCycle (Fin.last (m + 1)) p ↔
      p = Fin.last (m + 1) ∨ p = (Fin.last m).castSucc := by
    have hback : toPerm Y (Fin.last m).castSucc = Fin.last (m + 1) := by
      rw [hY, map_mul, map_inv, Equiv.Perm.mul_apply, toPerm_natGen _ m.lt_succ_self,
        Equiv.swap_inv, show (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc from rfl,
        show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl,
        Equiv.swap_apply_left, toPerm_inclusion_last]
    refine fun p => ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
      induction i with
      | zero => exact .inl rfl
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih ⟨i, by simp⟩ with h | h <;> rw [h]
        · exact .inr hYlast
        · exact .inl hback
    · rintro (rfl | rfl)
      · exact .refl _ _
      · exact hYlast ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  have hwind : (loopWinding Y (FreeGroup.of (Fin.last m))).toAdd = 1 := by
    rw [loopWinding, FreeGroup.lift_apply_of, if_pos ((hcyc _).2 (.inr rfl))]
    simp
  have hframe : slideFraming Y (FreeGroup.of (Fin.last m))
      (Fin.snoc (Fin.snoc (Fin.snoc φ f) f) (-1)) =
      Fin.snoc (Fin.snoc (Fin.snoc φ (f + 1)) (f + 1)) (-1) := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [slideFraming]
    | cast p =>
      induction p using Fin.lastCases with
      | last => simp [slideFraming, hwind, Equiv.Perm.SameCycle.refl]
      | cast p =>
        induction p using Fin.lastCases with
        | last => simp [slideFraming, hwind, hcyc]
        | cast p => simp [slideFraming, hcyc, Fin.ext_iff]; omega
  have hloop : lastLoop (m + 2) (Fin.last m).castSucc = s⁻¹ * t ^ 2 * s := by
    rw [lastLoop_eq_conj_succ (k := (Fin.last m).castSucc) (show m + 1 < m + 2 by omega),
      lastLoop_of_succ_eq rfl]
    simp [hs, ht]
  have h := closureClass_pairSlide (m + 1) Y (FreeGroup.of (Fin.last m))
    (Fin.snoc (Fin.snoc (Fin.snoc φ f) f) (-1))
  rw [hframe, hXi, pairLoop_of, outerLoop_of, Fin.snoc_last, hloop, lastLoop_of_succ_eq rfl,
    map_pow, inclusion_natGen (show m + 2 ≤ m + 3 by omega) (by simp)] at h
  simp only [Fin.val_last] at h
  -- on one side the new strand splits off
  have hsplit : closureClass (c * s⁻¹ * (s ^ 2 * (s⁻¹ * t ^ 2 * s)) * t ^ (2 * (-1) : ℤ))
      (Fin.snoc (Fin.snoc (Fin.snoc φ (f + 1)) (f + 1)) (-1)) =
        closureClass X (Fin.snoc φ (f + 1)) := by
    rw [show c * s⁻¹ * (s ^ 2 * (s⁻¹ * t ^ 2 * s)) * t ^ (2 * (-1) : ℤ) =
        c * t ^ 2 * (s * (t ^ 2)⁻¹) by simp only [pow_two]; group, (hct.pow_right 2).eq,
      show t ^ 2 * c * (s * (t ^ 2)⁻¹) = ((t ^ 2)⁻¹)⁻¹ * (c * s) * (t ^ 2)⁻¹ by group,
      closureClass_conj_of_pure _ (by rw [map_inv, ht, toPerm_natGen_sq, inv_one]),
      show c * s = inclusion (m + 2).le_succ (stabilization m.succ_pos X true) by
        rw [stabilization, map_mul, inclusion_inclusion, hc, hs, cond_true,
          natGen_of_lt (show m < m + 3 - 1 by omega)]
        simp,
      closureClass_inclusion _ _ (.inr rfl)]
    simpa using closureClass_stabilization X (Fin.snoc φ (f + 1)) true
  rw [sub_neg_eq_add, ← hsplit, h]
  -- the other is a stabilisation
  set Z := natGen (m + 2) m * inclusion (m + 1).le_succ X * natGen (m + 2) m with hZ
  have hc1 : s⁻¹ * t * s = t * s * t⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc s⁻¹ * t * s * t = s⁻¹ * (t * s * t) := by group
      _ = t * s := by rw [← hbr]; group
  have hst : s⁻¹ * (s⁻¹ * t ^ 2 * s) = t * (s * t⁻¹ * s) * t⁻¹ := by
    calc s⁻¹ * (s⁻¹ * t ^ 2 * s) = s⁻¹ * ((s⁻¹ * t * s) * (s⁻¹ * t * s)) := by
          simp only [pow_two]; group
      _ = (s⁻¹ * t * s) * (s * t⁻¹) := by nth_rw 1 [hc1]; nth_rw 1 [hc1]; group
      _ = _ := by rw [hc1]; group
  have hs' : (Fin.snoc (Fin.snoc (Fin.snoc φ (-1)) f) f : Fin (m + 3) → ℤ) ∘ toPerm s =
      Fin.snoc (Fin.snoc (Fin.snoc φ f) (-1)) f := by
    rw [hs, ← inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega),
      snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]
  have ht' : (Fin.snoc (Fin.snoc (Fin.snoc φ f) f) (-1) : Fin (m + 3) → ℤ) ∘ toPerm t =
      Fin.snoc (Fin.snoc (Fin.snoc φ f) (-1)) f := by
    rw [ht, snoc_snoc_comp_toPerm_natGen]
  calc closureClass (inclusion (m + 1).le_succ X * natGen (m + 2) m ^ 2)
        (Fin.snoc (Fin.snoc φ f) (-1))
      = closureClass Z (Fin.snoc (Fin.snoc φ (-1)) f) := by
        rw [← closureClass_conj Z (natGen (m + 2) m), snoc_snoc_comp_toPerm_natGen, hZ, pow_two]
        congr 1
        group
    _ = closureClass (c * (s * t⁻¹ * s)) (Fin.snoc (Fin.snoc (Fin.snoc φ f) (-1)) f) := by
        rw [← closureClass_stabilization Z _ false, Fin.snoc_last, ← closureClass_conj _ s, hs']
        congr 1
        rw [stabilization, hZ, map_mul, map_mul, inclusion_natGen _ (by omega),
          inclusion_inclusion, ← hc, ← hs, cond_false,
          show σ (n := m + 3) ⟨m + 2 - 1, by omega⟩ = t from by
            rw [ht, natGen_of_lt (show m + 1 < m + 3 - 1 by omega)]; rfl]
        group
    _ = _ := by
        rw [← closureClass_conj (c * s⁻¹ * (s⁻¹ * t ^ 2 * s)) t, ht', mul_assoc c, hst,
          show t⁻¹ * (c * (t * (s * t⁻¹ * s) * t⁻¹)) * t = t⁻¹ * (c * t) * (s * t⁻¹ * s) by group,
          hct.eq]
        congr 1
        group

/-- An unknot at the position before a pair clasped with both of its strands. -/
def claspPair (n : ℕ) : BraidGroup (n + 3) :=
  pairLoop (n + 1) (FreeGroup.of (Fin.last n))

/-- A loop of a new last strand passes a braid by the action of the inverse on the loop. -/
theorem lift_lastLoop_mul_inclusion' (u : FreeGroup (Fin n)) (β : BraidGroup n) :
    FreeGroup.lift (lastLoop n) u * inclusion n.le_succ β =
      inclusion n.le_succ β * FreeGroup.lift (lastLoop n) (loopAction β⁻¹ u) := by
  rw [inclusion_conj, map_inv]
  group

/-- A clasp of the last two of three strands seen from the first. -/
theorem natGen_conj_sq (n : ℕ) :
    natGen (n + 3) (n + 1) * natGen (n + 3) n ^ 2 * (natGen (n + 3) (n + 1))⁻¹ =
        (natGen (n + 3) n)⁻¹ * natGen (n + 3) (n + 1) ^ 2 * natGen (n + 3) n ∧
      (natGen (n + 3) (n + 1))⁻¹ * natGen (n + 3) n ^ 2 * natGen (n + 3) (n + 1) =
        natGen (n + 3) n * natGen (n + 3) (n + 1) ^ 2 * (natGen (n + 3) n)⁻¹ := by
  set s := natGen (n + 3) n
  set t := natGen (n + 3) (n + 1)
  have hbr : s * t * s = t * s * t := natGen_braid (by omega)
  have h₁ : t * s * t⁻¹ = s⁻¹ * t * s := by
    rw [mul_inv_eq_iff_eq_mul]
    calc t * s = s⁻¹ * (s * t * s) := by group
      _ = _ := by rw [hbr]; group
  have h₂ : t⁻¹ * s * t = s * t * s⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc t⁻¹ * s * t * s = t⁻¹ * (s * t * s) := by group
      _ = s * t := by rw [hbr]; group
  refine ⟨?_, ?_⟩
  · rw [← conj_pow, h₁, pow_two, pow_two]
    group
  · calc t⁻¹ * s ^ 2 * t = (t⁻¹ * s * t) ^ 2 := by simp only [pow_two]; group
      _ = _ := by rw [h₂, conj_pow]

/-- The clasp of a parallel pair as a word in the generators. -/
theorem claspPair_eq (n : ℕ) : claspPair n = natGen (n + 3) n ^ 2 *
    (natGen (n + 3) (n + 1) * natGen (n + 3) n ^ 2 * (natGen (n + 3) (n + 1))⁻¹) := by
  rw [claspPair, pairLoop_of, lastLoop_castSucc, lastLoop_of_succ_eq rfl, map_pow,
    inclusion_natGen (show n + 2 ≤ n + 3 by omega) (by simp), Fin.val_last]

section Classes

variable (β : BraidGroup n) (φ : Fin n → ℤ) (w : FreeGroup (Fin n)) {ε : ℤ}

/-- Numbers of the clasped unknot and the pair. -/
def claspFraming (ε : ℤ) : Fin (n + 3) → ℤ :=
  Fin.snoc (Fin.snoc (Fin.snoc φ 0) ε) 0

/-- The pair side by side is deleted with the unknot. -/
theorem closureClass_claspPair (hε : ε = 1 ∨ ε = -1) :
    closureClass (inclusion (show n ≤ n + 3 by omega) β * claspPair n *
        pairLoop (n + 1) (FreeGroup.map Fin.castSucc w)) (claspFraming φ ε) =
      closureClass β φ := by
  set s := natGen (n + 2) n with hs
  set X := inclusion (show n ≤ n + 2 by omega) β with hX
  set T := inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) w) with hT
  have hXlast : toPerm X (Fin.last (n + 1)) = Fin.last (n + 1) := by
    rw [hX, ← inclusion_inclusion n.le_succ (n + 1).le_succ, toPerm_inclusion_last]
  have hXs : Commute X s := inclusion_commute_natGen _ le_rfl β
  have h := closureClass_pairSlide (n + 1) X
    (FreeGroup.of (Fin.last n) * FreeGroup.map Fin.castSucc w)
    (Fin.snoc (Fin.snoc (Fin.snoc φ 0) ε) 0)
  rw [slideFraming_of_fixes_last hXlast, add_zero, Fin.snoc_last, mul_zero, zpow_zero, mul_one,
    map_mul (pairLoop (n + 1)), ← claspPair, ← mul_assoc, hX, inclusion_inclusion] at h
  rw [claspFraming, h, outerLoop_eq_conj]
  set t := natGen (n + 3) (n + 1) with ht
  have hct : Commute (inclusion (show n ≤ n + 3 by omega) β) t :=
    inclusion_commute_natGen _ (by omega) β
  rw [← closureClass_conj _ t, ht, snoc_snoc_comp_toPerm_natGen, ← ht,
    show t⁻¹ * (inclusion (show n ≤ n + 3 by omega) β * (t * inclusion (n + 2).le_succ
      (FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.of (Fin.last n) *
        FreeGroup.map Fin.castSucc w)) * t⁻¹)) * t =
      inclusion (n + 2).le_succ (X * FreeGroup.lift (lastLoop (n + 1))
        (FreeGroup.of (Fin.last n) * FreeGroup.map Fin.castSucc w)) by
      rw [map_mul (inclusion _), hX, inclusion_inclusion, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        hct.inv_right.symm.eq]
      group,
    closureClass_inclusion _ _ hε, map_mul, FreeGroup.lift_apply_of, lastLoop_of_succ_eq rfl,
    Fin.val_last, lift_lastLoop_map_castSucc, ← hT, ← hs, ← closureClass_conj _ s, hs,
    snoc_snoc_comp_toPerm_natGen, ← hs,
    show s⁻¹ * (X * (s ^ 2 * (s * T * s⁻¹))) * s = X * (s ^ 2 * T) by
      calc s⁻¹ * (X * (s ^ 2 * (s * T * s⁻¹))) * s = (s⁻¹ * X * s) * (s ^ 2 * T) := by group
        _ = _ := by rw [mul_assoc s⁻¹, hXs.eq, inv_mul_cancel_left],
    ← mul_assoc, closureClass_mul_comm _ (toPerm_inclusion _ _ (toPerm_lift_lastLoop w)),
    ← mul_assoc, hX, ← inclusion_inclusion n.le_succ (n + 1).le_succ, ← map_mul,
    lift_lastLoop_mul_inclusion', hs]
  exact closureClass_pair β φ _ (.inl rfl) 0

/-- Both strands of the pair lead to the same braid. -/
private theorem closureClass_clasp_loop (ψ : Fin (n + 3) → ℤ) :
    closureClass (inclusion (show n ≤ n + 3 by omega) β * natGen (n + 3) (n + 1) ^ 2 *
        (natGen (n + 3) n ^ 2 * inclusion (show n + 1 ≤ n + 3 by omega)
          (FreeGroup.lift (lastLoop n) w))) ψ =
      closureClass (inclusion (n + 2).le_succ (natGen (n + 2) n ^ 2 * inclusion (n + 1).le_succ
        (FreeGroup.lift (lastLoop n) w * inclusion n.le_succ β)) *
          natGen (n + 3) (n + 1) ^ 2) ψ := by
  rw [closureClass_mul_comm _ (by
    rw [map_mul, toPerm_natGen_sq, toPerm_inclusion _ _ (toPerm_lift_lastLoop w), one_mul]),
    map_mul (inclusion _), map_pow, inclusion_natGen (show n + 2 ≤ n + 3 by omega) (by omega),
    map_mul, map_mul, inclusion_inclusion, inclusion_inclusion, inclusion_inclusion]
  simp only [mul_assoc]

/-- The first strand of the pair along the loop. -/
theorem closureClass_claspPair_left :
    closureClass (inclusion (show n ≤ n + 3 by omega) β * claspPair n *
        inclusion (n + 2).le_succ
          (FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.map Fin.castSucc w))) (claspFraming φ ε) =
      closureClass (inclusion n.le_succ β * FreeGroup.lift (lastLoop n) w) (Fin.snoc φ ε) := by
  set s := natGen (n + 3) n with hs
  set t := natGen (n + 3) (n + 1) with ht
  set c := inclusion (show n ≤ n + 3 by omega) β
  have hcs : Commute c s := inclusion_commute_natGen _ le_rfl β
  have hψ : claspFraming φ ε ∘ toPerm s = Fin.snoc (Fin.snoc (Fin.snoc φ ε) 0) 0 := by
    rw [claspFraming, hs, ← inclusion_natGen (show n + 2 ≤ n + 3 by omega)
      (show n < n + 2 - 1 by omega), snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]
  rw [claspPair_eq, (natGen_conj_sq n).1, lift_lastLoop_map_castSucc, map_mul, map_mul, map_inv,
    inclusion_natGen (show n + 2 ≤ n + 3 by omega) (by omega), inclusion_inclusion, ← hs, ← ht,
    ← closureClass_conj _ s, hψ]
  set T := inclusion (show n + 1 ≤ n + 3 by omega) (FreeGroup.lift (lastLoop n) w) with hT
  rw [show s⁻¹ * (c * (s ^ 2 * (s⁻¹ * t ^ 2 * s)) * (s * T * s⁻¹)) * s =
      (s⁻¹ * c * s) * t ^ 2 * (s ^ 2 * T) by simp only [pow_two]; group, mul_assoc s⁻¹, hcs.eq,
    inv_mul_cancel_left, hs, ht, hT, closureClass_clasp_loop,
    show natGen (n + 2) n ^ 2 =
      FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.of (Fin.last n)) by
      rw [FreeGroup.lift_apply_of, lastLoop_of_succ_eq rfl, Fin.val_last],
    lift_lastLoop_mul_inclusion']
  exact (closureClass_pair _ _ _ (.inl rfl) 0).trans
    (closureClass_mul_comm _ (toPerm_lift_lastLoop w) _).symm

/-- The second strand of the pair along the loop. -/
theorem closureClass_claspPair_right (hε : ε = 1 ∨ ε = -1) :
    closureClass (inclusion (show n ≤ n + 3 by omega) β * claspPair n *
        outerLoop (n + 1) (FreeGroup.map Fin.castSucc w)) (claspFraming φ ε) =
      closureClass (inclusion n.le_succ β * FreeGroup.lift (lastLoop n) w) (Fin.snoc φ ε) := by
  set s := natGen (n + 3) n with hs
  set t := natGen (n + 3) (n + 1) with ht
  set c := inclusion (show n ≤ n + 3 by omega) β
  have hcs : Commute c s := inclusion_commute_natGen _ le_rfl β
  have hct : Commute c t := inclusion_commute_natGen _ (by omega) β
  have hψ : (claspFraming φ ε ∘ toPerm t) ∘ toPerm s =
      Fin.snoc (Fin.snoc (Fin.snoc φ 0) 0) ε := by
    rw [claspFraming, ht, snoc_snoc_comp_toPerm_natGen, hs,
      ← inclusion_natGen (show n + 2 ≤ n + 3 by omega)
        (show n < n + 2 - 1 by omega), snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]
  rw [outerLoop_eq_conj, claspPair_eq, lift_lastLoop_map_castSucc, map_mul (inclusion _),
    map_mul, map_inv,
    inclusion_natGen (show n + 2 ≤ n + 3 by omega) (by omega), inclusion_inclusion, ← hs, ← ht,
    ← closureClass_conj _ t, ← closureClass_conj _ s, hψ]
  set T := inclusion (show n + 1 ≤ n + 3 by omega) (FreeGroup.lift (lastLoop n) w) with hT
  rw [show s⁻¹ * (t⁻¹ * (c * (s ^ 2 * (t * s ^ 2 * t⁻¹)) * (t * (s * T * s⁻¹) * t⁻¹)) * t) * s =
      s⁻¹ * (t⁻¹ * c * t) * (t⁻¹ * s ^ 2 * t) * (s ^ 2 * (s * T)) by group,
    (natGen_conj_sq n).2, ← hs, ← ht, mul_assoc t⁻¹, hct.eq, inv_mul_cancel_left,
    show s⁻¹ * c * (s * t ^ 2 * s⁻¹) * (s ^ 2 * (s * T)) =
      (s⁻¹ * c * s) * t ^ 2 * (s ^ 2 * T) by simp only [pow_two]; group,
    mul_assoc s⁻¹, hcs.eq, inv_mul_cancel_left, hs, ht, hT, closureClass_clasp_loop]
  have hlast : ∀ {k : ℕ} {p : BraidGroup (k + 1)}, toPerm p = 1 → ∀ γ : BraidGroup k,
      toPerm (p * inclusion k.le_succ γ) (Fin.last k) = Fin.last k := fun hp γ => by
    rw [map_mul, hp, one_mul, toPerm_inclusion_last]
  rw [closureClass_clasp _ (hlast (toPerm_natGen_sq _ _) _) _ _ hε, zero_sub,
    ← closureClass_mul_comm _ (toPerm_natGen_sq _ _),
    closureClass_clasp _ (hlast (toPerm_lift_lastLoop w) _) _ _ (by omega), zero_sub, neg_neg,
    closureClass_mul_comm _ (toPerm_lift_lastLoop w)]

end Classes

end Canon.BraidGroup

end
