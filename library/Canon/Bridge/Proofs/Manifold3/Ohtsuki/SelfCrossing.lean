import Canon.Bridge.Proofs.Manifold3.Ohtsuki.LeafSlide

/-!
# A self-crossing traded for an unknot

A full twist, of either sign, of two strands on one component is undone by a new strand framed by
that sign which turns once around each of the two strands, in opposite senses: it links no
component. When the two strands lie at the last positions the new one can be carried in front of
them, so that the loop of the last strand keeps one turn fewer around its neighbour.

## Main definitions

* `Canon.BraidGroup.flankLoop`: a loop of the last strand seen past a strand put before the last
  two.

## Main results

* `Canon.BraidGroup.closureClass_clasp_of_neg`: a clasp against the framing number is blown down.
* `Canon.BraidGroup.closureClass_selfCrossing_neg`, `Canon.BraidGroup.closureClass_selfCrossing`:
  the two trades.
* `Canon.BraidGroup.exists_conj_flank_neg`, `Canon.BraidGroup.exists_conj_flank`: the new forms.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n m : ℕ}

theorem conj_braid_inv {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    b⁻¹ * a * b = a * b * a⁻¹ ∧ b * a * b⁻¹ = a⁻¹ * b * a := by
  refine ⟨?_, ?_⟩
  · rw [eq_mul_inv_iff_mul_eq]
    calc b⁻¹ * a * b * a = b⁻¹ * (a * b * a) := by group
      _ = a * b := by rw [h]; group
  · rw [mul_inv_eq_iff_eq_mul]
    calc b * a = a⁻¹ * (a * b * a) := by group
      _ = _ := by rw [h]; group

/-- The loop around the second strand from the end. -/
theorem lastLoop_castSucc_last (n : ℕ) :
    lastLoop (n + 2) (Fin.last n).castSucc =
      natGen (n + 3) (n + 1) * natGen (n + 3) n ^ 2 * (natGen (n + 3) (n + 1))⁻¹ := by
  rw [lastLoop_castSucc, lastLoop_of_succ_eq rfl, map_pow,
    inclusion_natGen _ (show ((Fin.last n : Fin (n + 1)) : ℕ) < n + 2 - 1 by simp), Fin.val_last]

/-- A new strand that clasps the last one against its framing number `η = ±1` is blown down: the
component of the last strand loses `η`. -/
theorem closureClass_clasp_of_neg (X : BraidGroup (m + 1)) (φ : Fin (m + 1) → ℤ) {η : ℤ}
    (hη : η = 1 ∨ η = -1) :
    closureClass (inclusion (m + 1).le_succ X * natGen (m + 2) m ^ (-(2 * η))) (Fin.snoc φ η) =
      closureClass X (fun p => φ p - open Classical in
        if (toPerm X).SameCycle (Fin.last m) p then η else 0) := by
  classical
  set ψ : Fin (m + 1) → ℤ := fun p => φ p -
    if (toPerm X).SameCycle (Fin.last m) p then η else 0 with hψ
  set c := inclusion (show m + 1 ≤ m + 3 by omega) X with hc
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1) with ht
  have hct : Commute c t := inclusion_commute_natGen _ le_rfl X
  obtain ⟨ht1, -⟩ := conj_braid_inv (a := s) (b := t) (natGen_braid (by omega))
  set Y := inclusion (m + 1).le_succ X * natGen (m + 2) m ^ η with hY
  have hXi : inclusion (m + 2).le_succ Y = c * s ^ η := by
    rw [hY, map_mul, map_zpow, inclusion_natGen _ (by omega), inclusion_inclusion]
  -- the stabilised component
  have hsw : toPerm (natGen (m + 2) m ^ η) =
      Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    rw [map_zpow, toPerm_natGen _ m.lt_succ_self]
    rcases hη with rfl | rfl
    · rw [zpow_one]; rfl
    · rw [zpow_neg_one, Equiv.swap_inv]; rfl
  have hπ : ∀ q, toPerm Y q = toPerm (inclusion (m + 1).le_succ X)
      (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) q) := fun q => by
    rw [hY, map_mul, Equiv.Perm.mul_apply, hsw]
  have hcyc : ∀ p : Fin (m + 1),
      (toPerm Y).SameCycle (Fin.last (m + 1)) p.castSucc ↔
        (toPerm X).SameCycle (Fin.last m) p := by
    intro p
    have hlast : toPerm Y (Fin.last (m + 1)) = (toPerm X (Fin.last m)).castSucc := by
      rw [hπ, Equiv.swap_apply_right, toPerm_inclusion_castSucc]
    have hmid : toPerm Y (Fin.last m).castSucc = Fin.last (m + 1) := by
      rw [hπ, Equiv.swap_apply_left, toPerm_inclusion_last]
    have hoth : ∀ q : Fin (m + 1), q ≠ Fin.last m →
        toPerm Y q.castSucc = (toPerm X q).castSucc := fun q hq => by
      rw [hπ, Equiv.swap_apply_of_ne_of_ne (fun e => hq (Fin.castSucc_inj.1 e))
        (Fin.castSucc_ne_last q), toPerm_inclusion_castSucc]
    -- the positions left of the new one are visited in the old order
    have hstep : ∀ q : Fin (m + 1),
        (toPerm Y).SameCycle q.castSucc (toPerm X q).castSucc := fun q => by
      rcases eq_or_ne q (Fin.last m) with rfl | hq
      · rw [← hlast, ← hmid]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _))
      · rw [← hoth q hq]
        exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    have hstart : (toPerm Y).SameCycle (Fin.last m).castSucc (Fin.last (m + 1)) :=
      hmid ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    constructor
    · intro h
      obtain ⟨i, -, hi⟩ := (hstart.trans h).exists_pow_eq'
      have key : ∀ i : ℕ, ∀ q, (toPerm Y ^ i) (Fin.last m).castSucc = q →
          ∀ r, q = Fin.castSucc r → (toPerm X).SameCycle (Fin.last m) r := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
          rintro q rfl r hr
          rcases i with _ | i
          · rw [pow_zero, Equiv.Perm.one_apply, Fin.castSucc_inj] at hr
            exact hr ▸ .refl _ _
          rw [pow_succ', Equiv.Perm.mul_apply] at hr
          obtain ⟨x, hx⟩ : ∃ x, (toPerm Y ^ i) (Fin.last m).castSucc = x := ⟨_, rfl⟩
          rw [hx] at hr
          induction x using Fin.lastCases with
          | last =>
            rw [hlast, Fin.castSucc_inj] at hr
            exact hr ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
          | cast x =>
            have hx' := ih i (Nat.lt_succ_self i) _ hx x rfl
            rcases eq_or_ne x (Fin.last m) with rfl | hxm
            · rw [hmid] at hr
              exact absurd hr.symm (Fin.castSucc_ne_last r)
            · rw [hoth x hxm, Fin.castSucc_inj] at hr
              exact hr ▸ Equiv.Perm.sameCycle_apply_right.2 hx'
      exact key i _ hi p rfl
    · intro h
      obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
      refine hstart.symm.trans ?_
      induction i with
      | zero => exact .refl _ _
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (ih ⟨i, by simp⟩).trans (hstep _)
  set u : FreeGroup (Fin (m + 1)) := FreeGroup.of (Fin.last m) ^ (-η) with hu
  have hwind : (loopWinding Y u).toAdd = -η := by
    rw [hu, map_zpow, toAdd_zpow, loopWinding, FreeGroup.lift_apply_of, if_pos
      ((hcyc _).2 (.refl _ _))]
    simp
  have hframe : slideFraming Y u (Fin.snoc (Fin.snoc φ (φ (Fin.last m))) η) =
      Fin.snoc (Fin.snoc ψ (ψ (Fin.last m))) η := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [slideFraming]
    | cast p =>
      induction p using Fin.lastCases with
      | last => simp [slideFraming, hwind, hψ, Equiv.Perm.SameCycle.refl]; omega
      | cast p =>
        simp only [slideFraming, Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hwind,
          hψ, hcyc]
        split_ifs <;> omega
  have h := closureClass_pairSlide (m + 1) Y u (Fin.snoc (Fin.snoc φ (φ (Fin.last m))) η)
  rw [hframe, hXi, hu, map_zpow, map_zpow, pairLoop_of, outerLoop_of, Fin.snoc_last,
    lastLoop_castSucc_last, lastLoop_of_succ_eq rfl, map_pow, Fin.val_last,
    inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega),
    ← hs, ← ht] at h
  -- the slid side splits
  have hleft : closureClass (c * s ^ η * (s ^ 2 * (t * s ^ 2 * t⁻¹)) ^ (-η) * t ^ (2 * η))
      (Fin.snoc (Fin.snoc ψ (ψ (Fin.last m))) η) = closureClass X ψ := by
    have hLs : t * s ^ 2 * t⁻¹ = s⁻¹ * t ^ 2 * s := (natGen_conj_sq m).1
    have e : c * s ^ η * (s ^ 2 * (t * s ^ 2 * t⁻¹)) ^ (-η) * t ^ (2 * η) =
        (t ^ (2 * η))⁻¹ * (c * s ^ (-η)) * t ^ (2 * η) := by
      rw [← mul_assoc ((t ^ (2 * η))⁻¹), ← (hct.zpow_right _).inv_right.eq, hLs]
      rcases hη with rfl | rfl <;> norm_num <;> simp only [pow_two] <;> group
    rw [e, closureClass_conj_of_pure _ (by
      rw [map_zpow, zpow_mul, zpow_two, ← map_mul, ← pow_two, ht, toPerm_natGen_sq, one_zpow])]
    have hcs : c * s ^ (-η) =
        inclusion (m + 2).le_succ (stabilization m.succ_pos X (decide (η = -1))) := by
      rw [stabilization, map_mul, inclusion_inclusion, hc]
      congr 1
      rcases hη with rfl | rfl <;>
        simp [hs, natGen_of_lt (show m < m + 3 - 1 by omega)]
    rw [hcs, closureClass_inclusion _ _ hη]
    exact closureClass_stabilization X ψ _
  -- the other is a stabilised clasp
  rw [hleft] at h
  rw [h]
  set Z := natGen (m + 2) m ^ (-1 - 2 * η) * inclusion (m + 1).le_succ X * natGen (m + 2) m
  have hZ : inclusion (m + 2).le_succ Z = s ^ (-1 - 2 * η) * c * s := by
    simp only [Z, map_mul, map_zpow, inclusion_inclusion,
      inclusion_natGen _ (show m < m + 2 - 1 by omega)]
    rfl
  have hst : t⁻¹ * (c * s ^ η * (t * s ^ 2 * t⁻¹) ^ (-η)) * t =
      c * s * (t ^ η * s ^ (-1 - 2 * η)) := by
    rw [conj_zpow]
    have hpow : t⁻¹ * s ^ η * t = s * t ^ η * s⁻¹ := by
      rcases hη with rfl | rfl
      · simpa using ht1
      · rw [zpow_neg_one, zpow_neg_one]
        have := congrArg (·⁻¹) ht1
        simpa [mul_inv_rev, mul_assoc] using this
    calc t⁻¹ * (c * s ^ η * (t * (s ^ 2) ^ (-η) * t⁻¹)) * t
        = (t⁻¹ * c) * s ^ η * t * (s ^ 2) ^ (-η) := by group
      _ = c * (t⁻¹ * s ^ η * t) * (s ^ 2) ^ (-η) := by rw [← hct.inv_right.eq]; group
      _ = _ := by
        rw [hpow, ← zpow_natCast s 2, ← zpow_mul]
        group
  have hφs : (Fin.snoc (Fin.snoc φ (φ (Fin.last m))) η : Fin (m + 3) → ℤ) ∘ toPerm t =
      Fin.snoc (Fin.snoc φ η) (φ (Fin.last m)) := by
    rw [ht, snoc_snoc_comp_toPerm_natGen]
  rw [← closureClass_conj (c * s ^ η * (t * s ^ 2 * t⁻¹) ^ (-η)) t, hφs, hst]
  rw [show c * s * (t ^ η * s ^ (-1 - 2 * η)) =
      (s ^ (-1 - 2 * η))⁻¹ * (inclusion (m + 2).le_succ Z * t ^ η) * s ^ (-1 - 2 * η) by
    rw [hZ]; group]
  have hsZ : toPerm (natGen (m + 2) m ^ (-1 - 2 * η)) = toPerm (natGen (m + 2) m) := by
    rw [show (-1 - 2 * η : ℤ) = 2 * (-η - 1) + 1 by ring, zpow_add, zpow_mul, zpow_one,
      map_mul, map_zpow, show natGen (m + 2) m ^ (2 : ℤ) = natGen (m + 2) m ^ 2 by norm_cast,
      toPerm_natGen_sq, one_zpow, one_mul]
  have hs' : (Fin.snoc (Fin.snoc φ η) (φ (Fin.last m)) : Fin (m + 3) → ℤ) =
      (Fin.snoc ((Fin.snoc φ η : Fin (m + 2) → ℤ) ∘ toPerm (natGen (m + 2) m))
        (φ (Fin.last m))) ∘ toPerm (s ^ (-1 - 2 * η)) := by
    rw [show s ^ (-1 - 2 * η) = inclusion (m + 2).le_succ (natGen (m + 2) m ^ (-1 - 2 * η)) by
      rw [map_zpow, inclusion_natGen _ (show m < m + 2 - 1 by omega)],
      snoc_comp_toPerm_inclusion, hsZ, Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul,
      ← pow_two, toPerm_natGen_sq, Equiv.Perm.coe_one, Function.comp_id]
  rw [hs', closureClass_conj]
  have hlastφ : ((Fin.snoc φ η : Fin (m + 2) → ℤ) ∘ toPerm (natGen (m + 2) m))
      (Fin.last (m + 1)) = φ (Fin.last m) := by
    rw [Function.comp_apply, toPerm_natGen _ m.lt_succ_self,
      show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl, Equiv.swap_apply_right,
      show (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc from rfl, Fin.snoc_castSucc]
  rw [show inclusion (m + 2).le_succ Z * t ^ η =
      stabilization (m + 1).succ_pos Z (decide (η = 1)) by
    rw [stabilization]
    congr 1
    rcases hη with rfl | rfl <;>
      simp [ht, natGen_of_lt (show m + 1 < m + 3 - 1 by omega)],
    ← hlastφ, closureClass_stabilization]
  rw [← closureClass_conj Z (natGen (m + 2) m)⁻¹, Function.comp_assoc, ← Equiv.Perm.coe_mul,
    ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.coe_one, Function.comp_id,
    show (natGen (m + 2) m)⁻¹⁻¹ * Z * (natGen (m + 2) m)⁻¹ =
      natGen (m + 2) m ^ (-(2 * η)) * inclusion (m + 1).le_succ X by
    simp only [Z]; group]
  refine closureClass_mul_comm _ ?_ _
  rw [neg_mul_eq_mul_neg, zpow_mul, map_zpow,
    show natGen (m + 2) m ^ (2 : ℤ) = natGen (m + 2) m ^ 2 by norm_cast, toPerm_natGen_sq,
    one_zpow]

/-- A full twist against the strands' orientation of two strands of one component, traded. -/
theorem closureClass_selfCrossing_aux (X : BraidGroup (n + 2))
    (hX : (toPerm X).SameCycle (Fin.last (n + 1)) (Fin.last n).castSucc)
    (φ : Fin (n + 2) → ℤ) (hφ : ∀ p, φ (toPerm X p) = φ p) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    closureClass (inclusion (n + 2).le_succ X *
        (natGen (n + 3) n ^ 2 * lastLoop (n + 2) (Fin.last n).castSucc) ^ (-η) *
          natGen (n + 3) (n + 1) ^ (2 * η)) (Fin.snoc φ η) =
      closureClass X φ := by
  classical
  set u : FreeGroup (Fin (n + 1)) := FreeGroup.of (Fin.last n) ^ (-η) with hu
  set C : Fin (n + 2) → Prop := fun p => (toPerm X).SameCycle (Fin.last (n + 1)) p
  set φ' : Fin (n + 2) → ℤ := fun p => φ p + if C p then η else 0 with hφ'
  have hwind : (loopWinding X u).toAdd = -η := by
    rw [hu, map_zpow, toAdd_zpow, loopWinding, FreeGroup.lift_apply_of, if_pos hX]
    simp
  have hframe : slideFraming X u (Fin.snoc φ' η) = Fin.snoc φ η := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [slideFraming]
    | cast p =>
      simp only [slideFraming, Fin.lastCases_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hwind,
        hφ', C]
      split_ifs <;> omega
  have h := closureClass_pairSlide (n + 1) X u (Fin.snoc φ' η)
  rw [hframe, hu, map_zpow, map_zpow, pairLoop_of, outerLoop_of, Fin.snoc_last,
    lastLoop_of_succ_eq rfl, map_pow, Fin.val_last,
    inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega)] at h
  rw [h, lastLoop_castSucc_last, (natGen_conj_sq n).1]
  set s := natGen (n + 3) n with hs
  set t := natGen (n + 3) (n + 1) with ht
  set g := natGen (n + 2) n with hg
  have hgs : inclusion (n + 2).le_succ g = s := inclusion_natGen _ (show n < n + 2 - 1 by omega)
  -- the circle is a meridian of the exchanged component
  have hsw : ∀ p, (toPerm X).SameCycle p (toPerm g p) := fun p => by
    rw [hg, toPerm_natGen _ n.lt_succ_self, Equiv.swap_apply_def]
    have hX' : (toPerm X).SameCycle (Fin.last n).castSucc (Fin.last (n + 1)) := hX.symm
    split_ifs with h₁ h₂
    · rw [h₁]; exact hX'
    · rw [h₂]; exact hX
    · exact .refl _ _
  have hφg : φ' ∘ toPerm g = φ' := funext fun p => by
    have hcy := hsw p
    simp only [hφ', C, Function.comp_apply]
    rw [if_congr ⟨fun h => h.trans hcy.symm, fun h => h.trans hcy⟩ rfl rfl]
    congr 1
    obtain ⟨i, -, hi⟩ := hcy.exists_pow_eq'
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hφ, ih]
  have hcomp : (Fin.snoc φ' η : Fin (n + 3) → ℤ) ∘ toPerm s⁻¹ = Fin.snoc φ' η := by
    have hi : toPerm g⁻¹ = toPerm g := by
      rw [map_inv, hg, toPerm_natGen _ n.lt_succ_self, Equiv.swap_inv]
    rw [← hgs, ← map_inv, snoc_comp_toPerm_inclusion, hi, hφg]
  rw [← closureClass_conj _ s⁻¹, hcomp,
    show s⁻¹⁻¹ * (inclusion (n + 2).le_succ X * (s⁻¹ * t ^ 2 * s) ^ (-η)) * s⁻¹ =
      inclusion (n + 2).le_succ (g * X * g⁻¹) * t ^ (-(2 * η)) by
    rw [map_mul, map_mul, map_inv, hgs, show s⁻¹ * t ^ 2 * s = s⁻¹ * t ^ 2 * s⁻¹⁻¹ by group,
      conj_zpow, ← zpow_natCast t 2, ← zpow_mul]
    group,
    closureClass_clasp_of_neg _ _ hη, ← closureClass_conj (g * X * g⁻¹) g,
    show g⁻¹ * (g * X * g⁻¹) * g = X by group]
  congr 1
  funext p
  have hcy : (toPerm (g * X * g⁻¹)).SameCycle (Fin.last (n + 1)) (toPerm g p) ↔ C p := by
    rw [map_mul, map_mul, map_inv, Equiv.Perm.sameCycle_conj]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hgl : (toPerm g).symm (Fin.last (n + 1)) = (Fin.last n).castSucc := by
      rw [Equiv.symm_apply_eq, hg, toPerm_natGen _ n.lt_succ_self]
      exact (Equiv.swap_apply_left _ _).symm
    rw [hgl]
    exact ⟨fun h => hX.trans h, fun h => hX.symm.trans h⟩
  have h₂ := congrFun hφg p
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂, if_congr hcy rfl rfl]
  simp only [hφ']
  split_ifs <;> omega

/-- **A negative self-crossing** is traded for an unknot framed `-1`. -/
theorem closureClass_selfCrossing_neg (A : BraidGroup (n + 2))
    (hA : (toPerm A).SameCycle (Fin.last (n + 1)) (Fin.last n).castSucc)
    (φ : Fin (n + 2) → ℤ) (hφ : ∀ p, φ (toPerm A p) = φ p) :
    closureClass (A * (natGen (n + 2) n ^ 2)⁻¹) φ =
      closureClass (inclusion (n + 2).le_succ A *
        (lastLoop (n + 2) (Fin.last n).castSucc * (natGen (n + 3) (n + 1) ^ 2)⁻¹))
        (Fin.snoc φ (-1)) := by
  have hπ : toPerm (A * (natGen (n + 2) n ^ 2)⁻¹) = toPerm A := by
    rw [map_mul, map_inv, toPerm_natGen_sq, inv_one, mul_one]
  rw [← closureClass_selfCrossing_aux _ (by rwa [hπ]) φ (by rwa [hπ]) (.inr rfl)]
  congr 1
  rw [map_mul, map_inv, map_pow, inclusion_natGen _ (show n < n + 2 - 1 by omega)]
  simp only [neg_neg, mul_neg, mul_one, zpow_neg, zpow_ofNat]
  group

/-- **A positive self-crossing** is traded for an unknot framed `1`. -/
theorem closureClass_selfCrossing (A : BraidGroup (n + 2))
    (hA : (toPerm A).SameCycle (Fin.last (n + 1)) (Fin.last n).castSucc)
    (φ : Fin (n + 2) → ℤ) (hφ : ∀ p, φ (toPerm A p) = φ p) :
    closureClass (A * natGen (n + 2) n ^ 2) φ =
      closureClass (inclusion (n + 2).le_succ A *
        (natGen (n + 3) (n + 1) ^ 2 * (lastLoop (n + 2) (Fin.last n).castSucc)⁻¹))
        (Fin.snoc φ 1) := by
  rw [closureClass_mul_comm A (toPerm_natGen_sq _ _)]
  set X := natGen (n + 2) n ^ 2 * A
  have hπ : toPerm X = toPerm A := by rw [map_mul, toPerm_natGen_sq, one_mul]
  rw [← closureClass_selfCrossing_aux X (by rwa [hπ]) φ (by rwa [hπ]) (.inl rfl)]
  set s := natGen (n + 3) n with hs
  set t := natGen (n + 3) (n + 1) with ht
  set L := lastLoop (n + 2) (Fin.last n).castSucc
  have hc : Commute (s ^ 2 * L)⁻¹ (t ^ 2) := by
    have h := pairLoop_commute_natGen (n := n + 1) (FreeGroup.of (Fin.last n))
    rw [pairLoop_of, lastLoop_of_succ_eq rfl, map_pow,
      inclusion_natGen (show n + 2 ≤ n + 3 by omega)
        (show ((Fin.last n : Fin (n + 1)) : ℕ) < n + 2 - 1
        by simp), Fin.val_last, ← hs] at h
    exact (h.pow_right 2).inv_left
  have hgs : inclusion (n + 2).le_succ (natGen (n + 2) n) = s :=
    inclusion_natGen _ (show n < n + 2 - 1 by omega)
  have e : inclusion (n + 2).le_succ X * (s ^ 2 * L) ^ (-1 : ℤ) * t ^ (2 * 1 : ℤ) =
      ((s ^ 2)⁻¹)⁻¹ * (inclusion (n + 2).le_succ A * (t ^ 2 * L⁻¹)) * (s ^ 2)⁻¹ := by
    rw [zpow_neg_one, mul_one, zpow_ofNat, mul_assoc, hc.eq, map_mul, map_pow, hgs]
    group
  rw [e, closureClass_conj_of_pure _ (by rw [map_inv, hs, toPerm_natGen_sq, inv_one])]

/-- The loop of the last strand when a strand is put before the last two, the loops around the
others turned past it. -/
def flankLoop : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 2)) :=
  FreeGroup.lift (Fin.lastCases (FreeGroup.of (Fin.last (n + 1))) fun i =>
    (FreeGroup.of (Fin.last n).castSucc)⁻¹ * FreeGroup.of i.castSucc.castSucc *
      FreeGroup.of (Fin.last n).castSucc)

/-- The passage of a strand to before the last two. -/
def flankBraid (n : ℕ) : BraidGroup (n + 3) :=
  natGen (n + 3) (n + 1) * natGen (n + 3) n

theorem flankBraid_conj (n : ℕ) :
    (flankBraid n)⁻¹ * natGen (n + 3) n * flankBraid n = natGen (n + 3) (n + 1) := by
  set s := natGen (n + 3) n
  set t := natGen (n + 3) (n + 1)
  have hbr : s * t * s = t * s * t := natGen_braid (by omega)
  calc (t * s)⁻¹ * s * (t * s) = s⁻¹ * t⁻¹ * (s * t * s) := by group
    _ = t := by rw [hbr]; group

theorem flankBraid_conj_inclusion (b : BraidGroup (n + 1)) :
    (flankBraid n)⁻¹ * inclusion (show n + 1 ≤ n + 3 by omega) b * flankBraid n =
      inclusion (n + 2).le_succ
        ((natGen (n + 2) n)⁻¹ * inclusion (n + 1).le_succ b * natGen (n + 2) n) := by
  rw [map_mul, map_mul, map_inv, inclusion_inclusion,
    inclusion_natGen _ (show n < n + 2 - 1 by omega), flankBraid, mul_inv_rev]
  set c := inclusion (show n + 1 ≤ n + 3 by omega) b
  have hct : Commute c (natGen (n + 3) (n + 1)) := inclusion_commute_natGen _ le_rfl b
  rw [mul_assoc (natGen (n + 3) n)⁻¹, ← hct.inv_right.eq]
  group

theorem flankBraid_conj_loop (z : FreeGroup (Fin (n + 1))) :
    (flankBraid n)⁻¹ * inclusion (n + 2).le_succ (FreeGroup.lift (lastLoop (n + 1)) z) *
        flankBraid n = FreeGroup.lift (lastLoop (n + 2)) (flankLoop z) := by
  refine DFunLike.congr_fun
    (f := (MulAut.conj (flankBraid n)⁻¹).toMonoidHom.comp
      ((inclusion (n + 2).le_succ).comp (FreeGroup.lift (lastLoop (n + 1)))))
    (g := (FreeGroup.lift (lastLoop (n + 2))).comp flankLoop)
    (FreeGroup.ext_hom _ _ fun i => ?_) z |> Eq.trans (by simp)
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, flankLoop]
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last, FreeGroup.lift_apply_of, lastLoop_of_succ_eq rfl,
      lastLoop_of_succ_eq rfl, map_pow, inclusion_natGen _ (by simp)]
    simp only [Fin.val_last, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [← flankBraid_conj]
    simp only [pow_two]
    group
  | cast i =>
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rw [Fin.lastCases_castSucc]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, lastLoop_castSucc,
      inclusion_natGen _ (show n < n + 2 - 1 by omega), inclusion_inclusion]
    set c := inclusion (show n + 1 ≤ n + 3 by omega) (lastLoop n i)
    set s := natGen (n + 3) n
    set t := natGen (n + 3) (n + 1)
    have hg : (flankBraid n)⁻¹ * s * flankBraid n = t := flankBraid_conj n
    have hct : Commute c t := inclusion_commute_natGen _ le_rfl _
    calc (flankBraid n)⁻¹ * (s * c * s⁻¹) * flankBraid n
        = ((flankBraid n)⁻¹ * s * flankBraid n) * ((flankBraid n)⁻¹ * c * flankBraid n) *
            ((flankBraid n)⁻¹ * s * flankBraid n)⁻¹ := by group
      _ = t * (s⁻¹ * (t⁻¹ * c * t) * s) * t⁻¹ := by
          rw [hg, show flankBraid n = t * s from rfl]; group
      _ = _ := by
        rw [mul_assoc t⁻¹, hct.eq, inv_mul_cancel_left, lastLoop_of_succ_eq rfl, map_pow]
        erw [show inclusion (n + 2).le_succ
            (natGen (n + 1 + 1) ((Fin.last n : Fin (n + 1)) : ℕ)) = s
          from inclusion_natGen _ (by simp)]
        simp only [pow_two]
        group

/-- The new form of a negative trade: the new strand in front, one turn fewer. -/
theorem exists_conj_flank_neg (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1))) :
    ∃ (g : BraidGroup (n + 3)) (b' : BraidGroup (n + 2)),
      g⁻¹ * (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ b *
          FreeGroup.lift (lastLoop (n + 1)) z * natGen (n + 2) n) *
          (lastLoop (n + 2) (Fin.last n).castSucc * (natGen (n + 3) (n + 1) ^ 2)⁻¹)) * g =
        natGen (n + 3) (n + 1) * inclusion (n + 2).le_succ b' *
          FreeGroup.lift (lastLoop (n + 2))
            ((FreeGroup.of (Fin.last n).castSucc)⁻¹ * flankLoop z) ∧
      toPerm g (Fin.last (n + 2)) = (Fin.last (n + 1)).castSucc := by
  set s := natGen (n + 3) n with hs
  set t := natGen (n + 3) (n + 1) with ht
  set g := flankBraid n with hg
  set b₁ := (natGen (n + 2) n)⁻¹ * inclusion (n + 1).le_succ b * natGen (n + 2) n with hb₁
  set F := FreeGroup.lift (lastLoop (n + 2)) (flankLoop z)
  refine ⟨g * (inclusion (n + 2).le_succ b₁ * F), natGen (n + 2) n ^ 2 * b₁, ?_, ?_⟩
  · have hgs : inclusion (n + 2).le_succ (natGen (n + 2) n) = s :=
      inclusion_natGen _ (show n < n + 2 - 1 by omega)
    have e₁ : inclusion (n + 2).le_succ (inclusion (n + 1).le_succ b *
        FreeGroup.lift (lastLoop (n + 1)) z * natGen (n + 2) n) =
        inclusion (show n + 1 ≤ n + 3 by omega) b *
          inclusion (n + 2).le_succ (FreeGroup.lift (lastLoop (n + 1)) z) * s := by
      rw [map_mul, map_mul, inclusion_inclusion, hgs]
    have e₂ : inclusion (n + 2).le_succ (natGen (n + 2) n ^ 2 * b₁) =
        s ^ 2 * inclusion (n + 2).le_succ b₁ := by rw [map_mul, map_pow, hgs]
    rw [e₁, e₂, map_mul (FreeGroup.lift _), map_inv (FreeGroup.lift (lastLoop (n + 2))),
      FreeGroup.lift_apply_of, lastLoop_castSucc_last, ← hs, ← ht]
    set c := inclusion (show n + 1 ≤ n + 3 by omega) b
    set Z := inclusion (n + 2).le_succ (FreeGroup.lift (lastLoop (n + 1)) z)
    set B := inclusion (n + 2).le_succ b₁ with hB
    have hct : Commute c t := inclusion_commute_natGen _ le_rfl _
    have hc : g⁻¹ * c * g = B := flankBraid_conj_inclusion b
    have hZ : g⁻¹ * Z * g = F := flankBraid_conj_loop z
    have hgc : g⁻¹ * s * g = t := flankBraid_conj n
    have hbr : s * t * s = t * s * t := natGen_braid (by omega)
    obtain ⟨-, h2⟩ := conj_braid_inv hbr
    have hE : t * s ^ 2 * t⁻¹ = s⁻¹ * t ^ 2 * s := (natGen_conj_sq n).1
    have hgt : g⁻¹ * t ^ 2 * g = t * s ^ 2 * t⁻¹ := by
      rw [hE, hg, flankBraid, ← hs, ← ht]
      simp only [pow_two]
      group
    have hgL : g⁻¹ * (t * s ^ 2 * t⁻¹) * g = s ^ 2 := by
      rw [hg, flankBraid, ← hs, ← ht]
      simp only [pow_two]
      group
    have hBE : Commute B (t * s ^ 2 * t⁻¹) := by
      have hB' : B = s⁻¹ * c * s := by
        rw [hB, hb₁, map_mul, map_mul, map_inv, inclusion_inclusion, hgs]
      rw [hE, hB']
      simpa using (Commute.conj_iff s⁻¹).2 (hct.pow_right 2)
    calc (g * (B * F))⁻¹ * (c * Z * s * (t * s ^ 2 * t⁻¹ * (t ^ 2)⁻¹)) * (g * (B * F))
        = (B * F)⁻¹ * ((g⁻¹ * c * g) * (g⁻¹ * Z * g) * (g⁻¹ * s * g) *
            (g⁻¹ * (t * s ^ 2 * t⁻¹) * g) * (g⁻¹ * t ^ 2 * g)⁻¹) * (B * F) := by group
      _ = t * s ^ 2 * ((t * s ^ 2 * t⁻¹)⁻¹ * B) * F := by
          rw [hc, hZ, hgc, hgL, hgt]; group
      _ = _ := by
        rw [← hBE.inv_right.eq]
        group
        rfl
  · rw [map_mul, Equiv.Perm.mul_apply, map_mul, toPerm_lift_lastLoop, mul_one,
      toPerm_inclusion_last, hg, flankBraid, map_mul, Equiv.Perm.mul_apply,
      toPerm_natGen _ (show n < n + 2 by omega),
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
      toPerm_natGen _ (show n + 1 < n + 2 by omega)]
    exact Equiv.swap_apply_right _ _

/-- Three generators seen past the passage of two strands to before the last two. -/
theorem conj_flankPassage {G : Type*} [Group G] {s t u : G} (hst : s * t * s = t * s * t)
    (htu : t * u * t = u * t * u) (hsu : Commute s u) :
    (t * s * (u * t))⁻¹ * s * (t * s * (u * t)) = u ∧
      (t * s * (u * t))⁻¹ * u * (t * s * (u * t)) = s ∧
      (t * s * (u * t))⁻¹ * (t * s ^ 2 * t⁻¹) * (t * s * (u * t)) = s * t ^ 2 * s⁻¹ ∧
      (t * s * (u * t))⁻¹ * t ^ 2 * (t * s * (u * t)) = s * (u * t ^ 2 * u⁻¹) * s⁻¹ ∧
      u * t ^ 2 * u⁻¹ = t⁻¹ * u ^ 2 * t ∧
      Commute (u * t ^ 2 * u⁻¹) (s * t ^ 2 * s⁻¹) := by
  obtain ⟨hts, hts'⟩ := conj_braid_inv hst
  obtain ⟨hut, -⟩ := conj_braid_inv htu.symm
  obtain ⟨-, htu₂⟩ := conj_braid_inv htu
  have hs2 : t⁻¹ * s ^ 2 * t = s * t ^ 2 * s⁻¹ := by
    calc t⁻¹ * s ^ 2 * t = (t⁻¹ * s * t) * (t⁻¹ * s * t) := by simp only [pow_two]; group
      _ = _ := by rw [hts]; simp only [pow_two]; group
  have hE : u * t ^ 2 * u⁻¹ = t⁻¹ * u ^ 2 * t := by
    calc u * t ^ 2 * u⁻¹ = (u * t * u⁻¹) * (u * t * u⁻¹) := by simp only [pow_two]; group
      _ = _ := by rw [htu₂]; simp only [pow_two]; group
  refine ⟨?_, ?_, ?_, ?_, hE, ?_⟩
  · calc (t * s * (u * t))⁻¹ * s * (t * s * (u * t))
        = t⁻¹ * u⁻¹ * (s⁻¹ * (t⁻¹ * s * t) * s) * u * t := by group
      _ = t⁻¹ * u⁻¹ * t * u * t := by rw [hts]; group
      _ = t⁻¹ * u⁻¹ * (t * u * t) := by group
      _ = u := by rw [htu]; group
  · calc (t * s * (u * t))⁻¹ * u * (t * s * (u * t))
        = t⁻¹ * u⁻¹ * s⁻¹ * (t⁻¹ * u * t) * s * u * t := by group
      _ = t⁻¹ * u⁻¹ * (s⁻¹ * u) * t * (u⁻¹ * s) * u * t := by rw [hut]; group
      _ = t⁻¹ * (s⁻¹ * t * s) * t := by rw [hsu.inv_left.eq, ← hsu.inv_right.eq]; group
      _ = _ := by rw [← hts']; group
  · calc (t * s * (u * t))⁻¹ * (t * s ^ 2 * t⁻¹) * (t * s * (u * t))
        = t⁻¹ * (u⁻¹ * s ^ 2 * u) * t := by simp only [pow_two]; group
      _ = _ := by rw [mul_assoc u⁻¹, (hsu.pow_left 2).eq, inv_mul_cancel_left, hs2]
  · have h1 : (t * s * (u * t))⁻¹ * t * (t * s * (u * t)) = s * (u * t * u⁻¹) * s⁻¹ := by
      calc (t * s * (u * t))⁻¹ * t * (t * s * (u * t))
          = t⁻¹ * u⁻¹ * (s⁻¹ * t * s) * u * t := by group
        _ = (t⁻¹ * u * t)⁻¹ * s * (t⁻¹ * u * t) := by rw [← hts']; group
        _ = u * t⁻¹ * (u⁻¹ * s * u) * t * u⁻¹ := by rw [hut]; group
        _ = u * (t⁻¹ * s * t) * u⁻¹ := by
            rw [mul_assoc u⁻¹, hsu.eq, inv_mul_cancel_left]; group
        _ = (u * s) * t * (s⁻¹ * u⁻¹) := by rw [hts]; group
        _ = (s * u) * t * (u⁻¹ * s⁻¹) := by rw [← hsu.eq, hsu.inv_inv.eq]
        _ = _ := by group
    calc (t * s * (u * t))⁻¹ * t ^ 2 * (t * s * (u * t))
        = ((t * s * (u * t))⁻¹ * t * (t * s * (u * t))) ^ 2 := by simp only [pow_two]; group
      _ = _ := by rw [h1]; simp only [pow_two]; group
  · rw [hE, ← hs2]
    simpa using (Commute.conj_iff t⁻¹).2 (hsu.symm.pow_pow 2 2)

/-- The new form of a positive trade: the new strand stabilised and both its positions in front,
one turn fewer. -/
theorem exists_conj_flank (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1))) :
    ∃ (g : BraidGroup (n + 4)) (b' : BraidGroup (n + 3)),
      g⁻¹ * stabilization (n + 2).succ_pos ((lastLoop (n + 2) (Fin.last n).castSucc)⁻¹ *
          inclusion (n + 2).le_succ (inclusion (n + 1).le_succ b *
            FreeGroup.lift (lastLoop (n + 1)) z * natGen (n + 2) n) *
          natGen (n + 3) (n + 1) ^ 2) true * g =
        natGen (n + 4) (n + 2) * inclusion (n + 3).le_succ b' *
          FreeGroup.lift (lastLoop (n + 3))
            (FreeGroup.of (Fin.last (n + 1)).castSucc * flankLoop (flankLoop z)) ∧
      toPerm g (Fin.last (n + 3)) = (Fin.last (n + 1)).castSucc.castSucc := by
  set s := natGen (n + 4) n with hs
  set t := natGen (n + 4) (n + 1) with ht
  set u := natGen (n + 4) (n + 2) with hu
  set L := inclusion (n + 3).le_succ (lastLoop (n + 2) (Fin.last n).castSucc) with hL
  set b₁ := (natGen (n + 2) n)⁻¹ * inclusion (n + 1).le_succ b * natGen (n + 2) n with hb₁
  set b₂ := (natGen (n + 3) (n + 1))⁻¹ * inclusion (n + 2).le_succ b₁ * natGen (n + 3) (n + 1)
    with hb₂
  set F := FreeGroup.lift (lastLoop (n + 3)) (flankLoop (flankLoop z))
  set B := inclusion (n + 3).le_succ b₂ with hB
  have hs₃ : inclusion (n + 3).le_succ (natGen (n + 3) n) = s :=
    inclusion_natGen _ (show n < n + 3 - 1 by omega)
  have ht₃ : inclusion (n + 3).le_succ (natGen (n + 3) (n + 1)) = t :=
    inclusion_natGen _ (show n + 1 < n + 3 - 1 by omega)
  have hg₁ : inclusion (n + 3).le_succ (flankBraid n) = t * s := by
    rw [flankBraid, map_mul, hs₃, ht₃]
  have hg₂ : flankBraid (n + 1) = u * t := rfl
  obtain ⟨hGs, hGu, hGL, hGt, hE, hEc⟩ := conj_flankPassage (s := s) (t := t) (u := u)
    (natGen_braid (by omega)) (natGen_braid (by omega)) (commute_natGen (Or.inl le_rfl))
  set E := u * t ^ 2 * u⁻¹ with hEdef
  refine ⟨L⁻¹ * (t * s * (u * t) * (B * F)), natGen (n + 3) n ^ 2 *
    (natGen (n + 3) (n + 1) ^ 2)⁻¹ * (natGen (n + 3) n)⁻¹ * b₂, ?_, ?_⟩
  · set c := inclusion (n + 3).le_succ
      (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ b)) with hc
    set Z := inclusion (n + 3).le_succ
      (inclusion (n + 2).le_succ (FreeGroup.lift (lastLoop (n + 1)) z))
    have hGc : (t * s * (u * t))⁻¹ * c * (t * s * (u * t)) = B := by
      have e₁ := congrArg (inclusion (n + 3).le_succ) (flankBraid_conj_inclusion (n := n) b)
      rw [map_mul, map_mul, map_inv, hg₁, ← hb₁, ← inclusion_inclusion (n + 1).le_succ
        (n + 2).le_succ] at e₁
      have e₂ := flankBraid_conj_inclusion (n := n + 1) b₁
      rw [← hb₂, hg₂, ← inclusion_inclusion (n + 2).le_succ (n + 3).le_succ] at e₂
      rw [hB, ← e₂, ← e₁]
      group
      rfl
    have hGZ : (t * s * (u * t))⁻¹ * Z * (t * s * (u * t)) = F := by
      have e₁ := congrArg (inclusion (n + 3).le_succ) (flankBraid_conj_loop z)
      rw [map_mul, map_mul, map_inv, hg₁] at e₁
      have e₂ := flankBraid_conj_loop (flankLoop z)
      rw [hg₂] at e₂
      rw [show F = _ from e₂.symm, ← e₁]
      group
      rfl
    have hL' : L = t * s ^ 2 * t⁻¹ := by
      rw [hL, lastLoop_castSucc_last, map_mul, map_mul, map_inv, map_pow, hs₃, ht₃]
    have hEB : Commute E B := by
      rw [hE, hB, hb₂, map_mul, map_mul, map_inv, ht₃, inclusion_inclusion]
      have h : Commute (u ^ 2) (inclusion (show n + 2 ≤ n + 4 by omega) b₁) :=
        ((inclusion_commute_natGen _ le_rfl b₁).pow_right 2).symm
      simpa using (Commute.conj_iff t⁻¹).2 h
    have hlast : σ (n := n + 4) (⟨n + 3 - 1, by omega⟩ : Fin (n + 4 - 1)) = u := by
      rw [hu, natGen_of_lt (show n + 2 < n + 4 - 1 by omega)]; rfl
    have hX : stabilization (n + 2).succ_pos ((lastLoop (n + 2) (Fin.last n).castSucc)⁻¹ *
        inclusion (n + 2).le_succ (inclusion (n + 1).le_succ b *
          FreeGroup.lift (lastLoop (n + 1)) z * natGen (n + 2) n) *
        natGen (n + 3) (n + 1) ^ 2) true = L⁻¹ * (c * Z * s) * t ^ 2 * u := by
      have hs₂ : inclusion (n + 2).le_succ (natGen (n + 2) n) = natGen (n + 3) n :=
        inclusion_natGen _ (show n < n + 2 - 1 by omega)
      have e : inclusion (n + 2).le_succ (inclusion (n + 1).le_succ b *
          FreeGroup.lift (lastLoop (n + 1)) z * natGen (n + 2) n) =
          inclusion (n + 2).le_succ (inclusion (n + 1).le_succ b) *
            inclusion (n + 2).le_succ (FreeGroup.lift (lastLoop (n + 1)) z) * natGen (n + 3) n := by
        rw [map_mul, map_mul, hs₂]
      rw [stabilization, cond_true, hlast, e, map_mul, map_mul, map_mul, map_mul, map_inv,
        map_pow, hs₃, ht₃]
    have hb' : inclusion (n + 3).le_succ (natGen (n + 3) n ^ 2 *
        (natGen (n + 3) (n + 1) ^ 2)⁻¹ * (natGen (n + 3) n)⁻¹ * b₂) =
          s ^ 2 * (t ^ 2)⁻¹ * s⁻¹ * B := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, hs₃, ht₃]
    have hgen : FreeGroup.lift (lastLoop (n + 3))
        (FreeGroup.of (Fin.last (n + 1)).castSucc * flankLoop (flankLoop z)) = E * F := by
      rw [map_mul, FreeGroup.lift_apply_of, lastLoop_castSucc_last (n + 1)]
    rw [hX, hb', hgen]
    calc (L⁻¹ * (t * s * (u * t) * (B * F)))⁻¹ * (L⁻¹ * (c * Z * s) * t ^ 2 * u) *
          (L⁻¹ * (t * s * (u * t) * (B * F)))
        = (B * F)⁻¹ * (((t * s * (u * t))⁻¹ * c * (t * s * (u * t))) *
            ((t * s * (u * t))⁻¹ * Z * (t * s * (u * t))) *
            ((t * s * (u * t))⁻¹ * s * (t * s * (u * t))) *
            ((t * s * (u * t))⁻¹ * t ^ 2 * (t * s * (u * t))) *
            ((t * s * (u * t))⁻¹ * u * (t * s * (u * t))) *
            ((t * s * (u * t))⁻¹ * (t * s ^ 2 * t⁻¹) * (t * s * (u * t)))⁻¹) * (B * F) := by
          rw [hL']; group
      _ = u * (s * (E * (s * t ^ 2 * s⁻¹)⁻¹)) * B * F := by
          rw [hGc, hGZ, hGs, hGt, hGu, hGL]; group
      _ = _ := by
          rw [hEc.inv_right.eq]
          calc u * (s * ((s * t ^ 2 * s⁻¹)⁻¹ * E)) * B * F
              = u * (s ^ 2 * (t ^ 2)⁻¹ * s⁻¹) * (E * B) * F := by simp only [pow_two]; group
            _ = _ := by rw [hEB.eq]; group
  · have p₁ : toPerm t (Fin.last (n + 3)) = Fin.last (n + 3) := by
      rw [ht, toPerm_natGen _ (show n + 1 < n + 3 by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have p₂ : toPerm u (Fin.last (n + 3)) = ⟨n + 2, by omega⟩ := by
      rw [hu, toPerm_natGen _ (show n + 2 < n + 3 by omega)]
      exact Equiv.swap_apply_right _ _
    have p₃ : toPerm s (⟨n + 2, by omega⟩ : Fin (n + 4)) = ⟨n + 2, by omega⟩ := by
      rw [hs, toPerm_natGen _ (show n < n + 3 by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have p₄ : toPerm t (⟨n + 2, by omega⟩ : Fin (n + 4)) = ⟨n + 1, by omega⟩ := by
      rw [ht, toPerm_natGen _ (show n + 1 < n + 3 by omega)]
      exact Equiv.swap_apply_right _ _
    simp only [map_mul, toPerm_lift_lastLoop, mul_one, Equiv.Perm.mul_apply, hB,
      toPerm_inclusion_last, F, p₁, p₂, p₃, p₄]
    rw [hL, map_inv, toPerm_inclusion _ _ (toPerm_lastLoop _ _), inv_one, Equiv.Perm.one_apply]
    rfl

end Canon.BraidGroup

end
