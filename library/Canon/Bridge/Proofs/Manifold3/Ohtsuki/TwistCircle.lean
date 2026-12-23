import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetMoves
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.SelfCrossing
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.SlotSlide

/-!
# A circle around one or two strands of a pure braid

A new strand framed `η = ±1` that turns once around a strand `a`, or once around each of two
strands `a` and `b`, is blown down. So a pure braid has the class of a braid with one more strand,
linking `a`, or `a` and `b`, once, in which the numbers of these strands and their linking number
are raised by `η`. The braid that is multiplied on is fixed by forgetting any other strand.

## Main results

* `Canon.BraidGroup.exists_twistCircle`: a circle around one strand.
* `Canon.BraidGroup.exists_twistCircle_pair`: a circle around two strands.
-/

noncomputable section

namespace Canon.BraidGroup

variable {m n : ℕ}

/-- A loop around one strand is a clasp carried by a braid of the strands before it. -/
theorem exists_lastLoop_eq_conj (a : Fin (m + 1)) : ∃ g : BraidGroup (m + 1),
    toPerm g (Fin.last m) = a ∧ lastLoop (m + 1) a = inclusion (m + 1).le_succ g *
      natGen (m + 2) m ^ 2 * (inclusion (m + 1).le_succ g)⁻¹ := by
  obtain ⟨g, hg⟩ := exists_loopAction a
  have e : lastLoop (m + 1) a = inclusion (m + 1).le_succ g *
      natGen (m + 2) m ^ 2 * (inclusion (m + 1).le_succ g)⁻¹ := by
    have h := inclusion_conj _ g (FreeGroup.of (Fin.last m))
    rwa [hg, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      lastLoop_of_succ_eq (k := Fin.last m) rfl, Fin.val_last] at h
  refine ⟨g, ?_, e⟩
  have h := crossingCount_conj_id (inclusion (m + 1).le_succ g)
    (β := lastLoop (m + 1) (Fin.last m)) (toPerm_lastLoop _ _) (Fin.last m).castSucc
    (Fin.last (m + 1))
  rw [toPerm_inclusion_castSucc, toPerm_inclusion_last, lastLoop_of_succ_eq (k := Fin.last m) rfl,
    Fin.val_last, ← e] at h
  have h₁ := crossingCount_band (isBand_pureLoop_of a)
    s((toPerm g (Fin.last m)).castSucc, Fin.last (m + 1))
  have h₂ := crossingCount_band (isBand_pureLoop_of (Fin.last m))
    s((Fin.last m).castSucc, Fin.last (m + 1))
  rw [coe_pureLoop, FreeGroup.lift_apply_of] at h₁ h₂
  rw [lastLoop_of_succ_eq (k := Fin.last m) rfl, Fin.val_last, if_pos rfl] at h₂
  rw [h, h₂] at h₁
  by_contra hne
  rw [if_neg fun he => ?_] at h₁
  · omega
  · rcases Sym2.eq_iff.1 he with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hne (Fin.castSucc_inj.1 h').symm
    · exact Fin.castSucc_ne_last _ h'.symm

/-- A strand framed `η = ±1` whose loop is one turn around `a` is blown down. -/
theorem closureClass_meridianCircle (X : BraidGroup n) (hX : toPerm X = 1) (a : Fin n)
    (φ : Fin n → ℤ) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    closureClass (inclusion n.le_succ X * lastLoop n a)
        (Fin.snoc (fun p => φ p + if p = a then η else 0) η) = closureClass X φ := by
  obtain _ | m := n
  · exact a.elim0
  obtain ⟨g, hga, he⟩ := exists_lastLoop_eq_conj a
  have hp : ∀ p, toPerm g p = a ↔ p = Fin.last m := fun p => by
    rw [← hga, (toPerm g).apply_eq_iff_eq]
  have hψ : (fun p => φ p + if p = a then η else 0) ∘ toPerm g =
      Fin.snoc (fun p => (φ ∘ toPerm g) p.castSucc) ((φ ∘ toPerm g) (Fin.last m) + η) := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [hga]
    | cast p => simp [hp]
  rw [← closureClass_conj (inclusion (m + 1).le_succ X * lastLoop (m + 1) a)
    (inclusion (m + 1).le_succ g), snoc_comp_toPerm_inclusion, hψ, he,
    show (inclusion (m + 1).le_succ g)⁻¹ * (inclusion (m + 1).le_succ X *
      (inclusion (m + 1).le_succ g * natGen (m + 2) m ^ 2 * (inclusion (m + 1).le_succ g)⁻¹)) *
        inclusion (m + 1).le_succ g =
      inclusion (m + 1).le_succ (g⁻¹ * X * g) * natGen (m + 2) m ^ 2 by
      rw [map_mul, map_mul, map_inv]; group,
    closureClass_clasp _ (by simp [hX]) _ _ hη, add_sub_cancel_right]
  conv_rhs => rw [← closureClass_conj X g]
  congr 1
  funext p
  induction p using Fin.lastCases <;> simp

/-- The three-strand relation of a band with the crossing past its second strand. -/
theorem lastLoop_relation (a : Fin m) :
    natGen (m + 2) m * inclusion (m + 1).le_succ (lastLoop m a) * natGen (m + 2) m *
        inclusion (m + 1).le_succ (lastLoop m a) =
      inclusion (m + 1).le_succ (lastLoop m a) * natGen (m + 2) m *
        inclusion (m + 1).le_succ (lastLoop m a) * natGen (m + 2) m := by
  obtain _ | k := m
  · exact a.elim0
  obtain ⟨g, -, he⟩ := exists_lastLoop_eq_conj a
  set p := natGen (k + 3) k
  set q := natGen (k + 3) (k + 1)
  set G := inclusion (show k + 1 ≤ k + 3 by omega) g
  have hA : inclusion (k + 2).le_succ (lastLoop (k + 1) a) = G * p ^ 2 * G⁻¹ := by
    rw [he, map_mul, map_mul, map_inv, map_pow, inclusion_inclusion,
      inclusion_natGen _ (show k < k + 2 - 1 by omega)]
  have hGq : Commute G q := inclusion_commute_natGen _ le_rfl g
  have hb : p * q * p = q * p * q := natGen_braid (n := k + 3) (i := k) (by omega)
  have hpq : q * p ^ 2 * q * p ^ 2 = p ^ 2 * q * p ^ 2 * q := by
    calc q * p ^ 2 * q * p ^ 2 = q * p * (p * q * p) * p := by simp only [pow_two]; group
      _ = q * p * (q * p * q) * p := by rw [hb]
      _ = (q * p * q) * (p * q * p) := by group
      _ = (p * q * p) * (q * p * q) := by rw [hb]
      _ = p * (q * p * q) * p * q := by group
      _ = p * (p * q * p) * p * q := by rw [hb]
      _ = _ := by simp only [pow_two]; group
  have hq : q = G * q * G⁻¹ := by rw [hGq.eq]; group
  rw [hA]
  conv_lhs => rw [hq]
  conv_rhs => rw [hq]
  calc G * q * G⁻¹ * (G * p ^ 2 * G⁻¹) * (G * q * G⁻¹) * (G * p ^ 2 * G⁻¹)
      = G * (q * p ^ 2 * q * p ^ 2) * G⁻¹ := by group
    _ = G * (p ^ 2 * q * p ^ 2 * q) * G⁻¹ := by rw [hpq]
    _ = _ := by group

/-- A strand framed `1` that turns once around `a` and once around the last strand is a full twist
of the two against it. -/
theorem closureClass_pairCircle_one (X : BraidGroup (m + 1)) (hX : toPerm X = 1) (a : Fin m)
    (φ : Fin m → ℤ) (f : ℤ) :
    closureClass (inclusion (m + 1).le_succ (X * lastLoop m a) *
        FreeGroup.lift (lastLoop (m + 1))
          (FreeGroup.of a.castSucc * FreeGroup.of (Fin.last m)))
        (Fin.snoc (Fin.snoc (fun p => φ p + if p = a then 1 else 0) (f + 1)) 1) =
      closureClass X (Fin.snoc φ f) := by
  set φ' : Fin m → ℤ := fun p => φ p + if p = a then 1 else 0
  have hφ : (fun p => (Fin.snoc φ f : Fin (m + 1) → ℤ) p + if p = a.castSucc then 1 else 0) =
      Fin.snoc φ' f := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [(Fin.castSucc_ne_last a).symm]
    | cast p => simp [φ']
  rw [← closureClass_meridianCircle X hX a.castSucc (Fin.snoc φ f) (.inl rfl), hφ]
  have h := closureClass_pairSlide m X (FreeGroup.of a) (Fin.snoc (Fin.snoc φ' f) 1)
  rw [slideFraming_of_fixes_last (by simp [hX]), pairLoop_of, outerLoop_of, Fin.snoc_last,
    mul_one] at h
  rw [← h, map_mul (FreeGroup.lift _), FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    lastLoop_of_succ_eq (k := Fin.last m) rfl, Fin.val_last, map_mul (inclusion _)]
  norm_cast
  simp only [mul_assoc]

/-- A strand framed `-1` that turns once around `a` and once around the last strand is a full twist
of the two with it. -/
theorem closureClass_pairCircle_neg (X : BraidGroup (m + 1)) (hX : toPerm X = 1) (a : Fin m)
    (φ : Fin m → ℤ) (f : ℤ) :
    closureClass (inclusion (m + 1).le_succ X *
        FreeGroup.lift (lastLoop (m + 1))
          (FreeGroup.of a.castSucc * FreeGroup.of (Fin.last m)))
        (Fin.snoc (Fin.snoc (fun p => φ p + if p = a then -1 else 0) (f + -1)) (-1)) =
      closureClass (X * lastLoop m a) (Fin.snoc φ f) := by
  set φ' : Fin m → ℤ := fun p => φ p + if p = a then -1 else 0
  have hφ : (fun p => (Fin.snoc φ f : Fin (m + 1) → ℤ) p + if p = a.castSucc then -1 else 0) =
      Fin.snoc φ' f := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [(Fin.castSucc_ne_last a).symm]
    | cast p => simp [φ']
  -- slide the stabilised last strand over the circle
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1) with ht
  set c := inclusion (show m + 1 ≤ m + 3 by omega) X with hc
  set A := inclusion (show m + 1 ≤ m + 3 by omega) (lastLoop m a) with hA
  have hbr : s * t * s = t * s * t := natGen_braid (n := m + 3) (i := m) (by omega)
  obtain ⟨ht1, ht2⟩ := conj_braid_inv (a := s) (b := t) hbr
  have hct : Commute c t := inclusion_commute_natGen _ le_rfl X
  have hAt : Commute A t := inclusion_commute_natGen _ le_rfl _
  set Y := inclusion (m + 1).le_succ X * (natGen (m + 2) m)⁻¹ with hY
  have hXi : inclusion (m + 2).le_succ Y = c * s⁻¹ := by
    rw [hY, map_mul, map_inv, inclusion_natGen _ (by omega), inclusion_inclusion]
  have hπ : toPerm Y = Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    rw [hY, map_mul, toPerm_inclusion _ _ hX, one_mul, map_inv, toPerm_natGen _ m.lt_succ_self,
      Equiv.swap_inv]
    rfl
  have hcyc : ∀ p, (toPerm Y).SameCycle (Fin.last (m + 1)) p ↔
      p = Fin.last (m + 1) ∨ p = (Fin.last m).castSucc := by
    rw [hπ]
    refine fun p => ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
      induction i with
      | zero => exact .inl rfl
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih ⟨i, by simp⟩ with h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl)
      · exact .refl _ _
      · exact ⟨1, by simp⟩
  set u := FreeGroup.of a.castSucc * FreeGroup.of (Fin.last m) with hu
  have hwind : (loopWinding Y u).toAdd = 1 := by
    rw [hu, map_mul, loopWinding, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      if_pos ((hcyc _).2 (.inr rfl)), if_neg]
    · simp
    · rw [hcyc]
      simp [Fin.ext_iff]
      omega
  have hframe : slideFraming Y u (Fin.snoc (Fin.snoc (Fin.snoc φ' (f + -1)) (f + -1)) (-1)) =
      Fin.snoc (Fin.snoc (Fin.snoc φ' f) f) (-1) := by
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
  have hLa : inclusion (m + 2).le_succ (lastLoop (m + 1) a.castSucc) = s * A * s⁻¹ := by
    rw [lastLoop_castSucc, map_mul, map_mul, map_inv, inclusion_natGen _ (by omega),
      inclusion_inclusion]
  have hLb : inclusion (m + 2).le_succ (lastLoop (m + 1) (Fin.last m)) = s ^ 2 := by
    rw [lastLoop_of_succ_eq rfl, map_pow, Fin.val_last, inclusion_natGen _ (by omega)]
  have hOa : lastLoop (m + 2) a.castSucc.castSucc = t * (s * A * s⁻¹) * t⁻¹ := by
    rw [lastLoop_castSucc, hLa]
  have hOb : lastLoop (m + 2) (Fin.last m).castSucc = t * s ^ 2 * t⁻¹ := by
    rw [lastLoop_castSucc, hLb]
  have h := closureClass_pairSlide (m + 1) Y u
    (Fin.snoc (Fin.snoc (Fin.snoc φ' (f + -1)) (f + -1)) (-1))
  rw [hframe, hXi, hu, map_mul, map_mul, pairLoop_of, pairLoop_of, outerLoop_of, outerLoop_of,
    Fin.snoc_last, hLa, hLb, hOa, hOb] at h
  rw [← ht] at h
  have hperm : ∀ (ψ : Fin m → ℤ) (x y z : ℤ),
      (Fin.snoc (Fin.snoc (Fin.snoc ψ x) y) z : Fin (m + 3) → ℤ) ∘ toPerm t =
          Fin.snoc (Fin.snoc (Fin.snoc ψ x) z) y ∧
        (Fin.snoc (Fin.snoc (Fin.snoc ψ x) y) z : Fin (m + 3) → ℤ) ∘ toPerm s =
          Fin.snoc (Fin.snoc (Fin.snoc ψ y) x) z := fun ψ x y z => by
    refine ⟨by rw [ht, snoc_snoc_comp_toPerm_natGen], ?_⟩
    rw [hs, ← inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega),
      snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]
  have hst : ∀ Z : BraidGroup (m + 2), ∀ o : Bool,
      stabilization (m + 1).succ_pos Z o = inclusion (m + 2).le_succ Z * (if o then t else t⁻¹) :=
    fun Z o => by
      cases o <;> simp [stabilization, ht, natGen_of_lt (show m + 1 < m + 3 - 1 by omega)]
  -- the slid side splits off a meridian of `a`
  have hleft : closureClass
      (c * s⁻¹ * (s * A * s⁻¹ * (t * (s * A * s⁻¹) * t⁻¹) * (s ^ 2 * (t * s ^ 2 * t⁻¹))) *
        t ^ (2 * (-1) : ℤ)) (Fin.snoc (Fin.snoc (Fin.snoc φ' f) f) (-1)) =
      closureClass (X * lastLoop m a) (Fin.snoc φ f) := by
    set Z := (natGen (m + 2) m ^ 2)⁻¹ * inclusion (m + 1).le_succ (lastLoop m a) *
      natGen (m + 2) m * inclusion (m + 1).le_succ X * inclusion (m + 1).le_succ (lastLoop m a) *
      natGen (m + 2) m with hZ
    have hZi : inclusion (m + 2).le_succ Z = (s ^ 2)⁻¹ * A * s * c * A * s := by
      simp only [hZ, map_mul, map_inv, map_pow, inclusion_inclusion,
        inclusion_natGen (m + 2).le_succ (show m < m + 2 - 1 by omega)]
      rfl
    have e₁ : c * s⁻¹ * (s * A * s⁻¹ * (t * (s * A * s⁻¹) * t⁻¹) * (s ^ 2 * (t * s ^ 2 * t⁻¹))) *
        t ^ (2 * (-1) : ℤ) = t * (c * A * s * t * A * s * (t ^ 2)⁻¹) * t⁻¹ := by
      have hb2 : s ^ 2 * (t * s ^ 2 * t⁻¹) = s * t ^ 2 * s := by
        rw [show t * s ^ 2 * t⁻¹ = (t * s * t⁻¹) ^ 2 by simp only [pow_two]; group, ht2]
        simp only [pow_two]; group
      have hs' : s⁻¹ * t⁻¹ * s = t * s⁻¹ * t⁻¹ := by
        have := congrArg (·⁻¹) ht2
        simpa [mul_inv_rev, mul_assoc] using this.symm
      have hA1 : t⁻¹ * A * t = A := by rw [mul_assoc, hAt.eq]; group
      rw [hb2, show t ^ (2 * (-1) : ℤ) = (t ^ 2)⁻¹ by norm_num]
      calc c * s⁻¹ * (s * A * s⁻¹ * (t * (s * A * s⁻¹) * t⁻¹) * (s * t ^ 2 * s)) * (t ^ 2)⁻¹
          = c * A * (s⁻¹ * t * s) * A * (s⁻¹ * t⁻¹ * s) * t ^ 2 * s * (t ^ 2)⁻¹ := by group
        _ = c * A * (t * s * t⁻¹) * A * (t * s⁻¹ * t⁻¹) * t ^ 2 * s * (t ^ 2)⁻¹ := by
          rw [hs', ← ht2]
        _ = c * A * t * s * (t⁻¹ * A * t) * (s⁻¹ * t * s) * (t ^ 2)⁻¹ := by
          simp only [pow_two]; group
        _ = c * (A * t) * s * A * (t * s * t⁻¹) * (t ^ 2)⁻¹ := by rw [hA1, ← ht2]; group
        _ = (c * t) * A * s * (A * t) * s * t⁻¹ * (t ^ 2)⁻¹ := by
          rw [show c * (A * t) = c * (t * A) by rw [hAt.eq]]; group
        _ = _ := by rw [hct.eq, hAt.eq]; simp only [pow_two]; group
    have e₂ : (t ^ 2)⁻¹ * (c * A * s * t * A * s) =
        c * A * s * t * (s ^ 2)⁻¹ * A * s := by
      have h' : (t ^ 2)⁻¹ * s * t = s * t * (s ^ 2)⁻¹ := by
        calc (t ^ 2)⁻¹ * s * t = t⁻¹ * (t⁻¹ * s * t) := by simp only [pow_two]; group
          _ = t⁻¹ * (s * t * s⁻¹) := by rw [ht1]
          _ = (t⁻¹ * s * t) * s⁻¹ := by group
          _ = _ := by rw [ht1]; simp only [pow_two]; group
      calc (t ^ 2)⁻¹ * (c * A * s * t * A * s)
          = ((t ^ 2)⁻¹ * c) * A * s * t * A * s := by group
        _ = c * ((t ^ 2)⁻¹ * A) * s * t * A * s := by
          rw [← (hct.pow_right 2).inv_right.eq]; group
        _ = c * A * ((t ^ 2)⁻¹ * s * t) * A * s := by
          rw [← (hAt.pow_right 2).inv_right.eq]; group
        _ = _ := by rw [h']; group
    rw [e₁, show t * (c * A * s * t * A * s * (t ^ 2)⁻¹) * t⁻¹ =
      t⁻¹⁻¹ * (c * A * s * t * A * s * (t ^ 2)⁻¹) * t⁻¹ by group]
    rw [show Fin.snoc (Fin.snoc (Fin.snoc φ' f) f) (-1) =
        (Fin.snoc (Fin.snoc (Fin.snoc φ' f) (-1)) f : Fin (m + 3) → ℤ) ∘ toPerm t⁻¹ by
      rw [map_inv, ht, toPerm_natGen (m + 2) (show m + 1 < m + 2 by omega), Equiv.swap_inv,
        ← toPerm_natGen (m + 2) (show m + 1 < m + 2 by omega), ← ht, (hperm _ _ _ _).1],
      closureClass_conj, closureClass_mul_comm _ (by
        rw [map_inv, ht, toPerm_natGen_sq, inv_one]), e₂, ← closureClass_conj _ (c * A * s * t)]
    rw [show (c * A * s * t)⁻¹ * (c * A * s * t * (s ^ 2)⁻¹ * A * s) * (c * A * s * t) =
        (s ^ 2)⁻¹ * A * s * c * A * s * t by group, ← hZi]
    have hφ3 : (Fin.snoc (Fin.snoc (Fin.snoc φ' f) (-1)) f : Fin (m + 3) → ℤ) ∘
        toPerm (c * A * s * t) = Fin.snoc (Fin.snoc (Fin.snoc φ' (-1)) f) f := by
      have hcA : toPerm (c * A) = 1 := by
        rw [hc, hA, ← map_mul, toPerm_inclusion _ _ (by rw [map_mul, hX, toPerm_lastLoop, one_mul])]
      rw [map_mul, map_mul, hcA, one_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc,
        (hperm _ _ _ _).2, (hperm _ _ _ _).1]
    rw [hφ3, show inclusion (m + 2).le_succ Z * t =
        stabilization (m + 1).succ_pos Z true by rw [hst]; simp]
    have hstab := closureClass_stabilization Z (Fin.snoc (Fin.snoc φ' (-1)) f) true
    rw [Fin.snoc_last] at hstab
    rw [hstab, ← closureClass_conj Z (natGen (m + 2) m)⁻¹, map_inv,
      toPerm_natGen _ m.lt_succ_self, Equiv.swap_inv, ← toPerm_natGen _ m.lt_succ_self,
      snoc_snoc_comp_toPerm_natGen, inv_inv]
    set S := natGen (m + 2) m
    set B := inclusion (m + 1).le_succ (lastLoop m a) with hB
    have hSB : S⁻¹ * B * S = B * (S * B * S⁻¹) * B⁻¹ := by
      have hr := lastLoop_relation a
      calc S⁻¹ * B * S = S⁻¹ * (B * S * B * S) * S⁻¹ * B⁻¹ := by group
        _ = S⁻¹ * (S * B * S * B) * S⁻¹ * B⁻¹ := by rw [hr]
        _ = _ := by group
    rw [show S * Z * S⁻¹ = (S⁻¹ * B * S) * inclusion (m + 1).le_succ X * B by
        rw [hZ]; simp only [pow_two]; group, hSB,
      ← closureClass_conj_of_pure _ (g := B)
        (by rw [hB]; exact toPerm_inclusion _ _ (toPerm_lastLoop _ _)),
      show B⁻¹ * (B * (S * B * S⁻¹) * B⁻¹ * inclusion (m + 1).le_succ X * B) * B =
        (S * B * S⁻¹) * inclusion (m + 1).le_succ ((lastLoop m a)⁻¹ * (X * lastLoop m a) *
          lastLoop m a) by rw [map_mul, map_mul, map_mul, map_inv, ← hB]; group,
      hB, ← lastLoop_castSucc, ← closureClass_mul_comm _ (toPerm_lastLoop _ _)]
    have hXA : toPerm ((lastLoop m a)⁻¹ * (X * lastLoop m a) * lastLoop m a) = 1 := by
      simp [hX, toPerm_lastLoop]
    rw [← hφ, closureClass_meridianCircle _ hXA a.castSucc _ (.inr rfl),
      closureClass_conj_of_pure _ (toPerm_lastLoop _ _)]
  -- the other side is the circle around both
  have hright : closureClass (c * s⁻¹ * (t * (s * A * s⁻¹) * t⁻¹ * (t * s ^ 2 * t⁻¹)))
      (Fin.snoc (Fin.snoc (Fin.snoc φ' (f + -1)) (f + -1)) (-1)) =
      closureClass (inclusion (m + 1).le_succ X * FreeGroup.lift (lastLoop (m + 1))
        (FreeGroup.of a.castSucc * FreeGroup.of (Fin.last m)))
        (Fin.snoc (Fin.snoc φ' (f + -1)) (-1)) := by
    set S := natGen (m + 2) m
    set Z := S * inclusion (m + 1).le_succ X * S * inclusion (m + 1).le_succ (lastLoop m a)
      with hZ
    have hZi : inclusion (m + 2).le_succ Z = s * c * s * A := by
      simp only [hZ, S, map_mul, inclusion_inclusion,
        inclusion_natGen (m + 2).le_succ (show m < m + 2 - 1 by omega)]
      rfl
    have e₁ : c * s⁻¹ * (t * (s * A * s⁻¹) * t⁻¹ * (t * s ^ 2 * t⁻¹)) =
        t * (c * s * A * t⁻¹ * s) * t⁻¹ := by
      calc c * s⁻¹ * (t * (s * A * s⁻¹) * t⁻¹ * (t * s ^ 2 * t⁻¹))
          = c * (s⁻¹ * t * s) * A * s * t⁻¹ := by simp only [pow_two]; group
        _ = (c * t) * s * (t⁻¹ * A) * s * t⁻¹ := by rw [← ht2]; group
        _ = _ := by rw [hct.eq, ← hAt.inv_right.eq]; group
    rw [e₁, show t * (c * s * A * t⁻¹ * s) * t⁻¹ =
      t⁻¹⁻¹ * (c * s * A * t⁻¹ * s) * t⁻¹ by group]
    rw [show Fin.snoc (Fin.snoc (Fin.snoc φ' (f + -1)) (f + -1)) (-1) =
        (Fin.snoc (Fin.snoc (Fin.snoc φ' (f + -1)) (-1)) (f + -1) : Fin (m + 3) → ℤ) ∘
          toPerm t⁻¹ by
      rw [map_inv, ht, toPerm_natGen (m + 2) (show m + 1 < m + 2 by omega), Equiv.swap_inv,
        ← toPerm_natGen (m + 2) (show m + 1 < m + 2 by omega), ← ht, (hperm _ _ _ _).1],
      closureClass_conj, ← closureClass_conj _ s⁻¹, inv_inv,
      show s * (c * s * A * t⁻¹ * s) * s⁻¹ = inclusion (m + 2).le_succ Z * t⁻¹ by rw [hZi]; group]
    rw [show (Fin.snoc (Fin.snoc (Fin.snoc φ' (f + -1)) (-1)) (f + -1) : Fin (m + 3) → ℤ) ∘
        toPerm s⁻¹ = Fin.snoc (Fin.snoc (Fin.snoc φ' (-1)) (f + -1)) (f + -1) by
      rw [map_inv, hs, toPerm_natGen (m + 2) (show m < m + 2 by omega), Equiv.swap_inv,
        ← toPerm_natGen (m + 2) (show m < m + 2 by omega), ← hs, (hperm _ _ _ _).2],
      show inclusion (m + 2).le_succ Z * t⁻¹ = stabilization (m + 1).succ_pos Z false by
        rw [hst]; simp]
    have hstab := closureClass_stabilization Z (Fin.snoc (Fin.snoc φ' (-1)) (f + -1)) false
    rw [Fin.snoc_last] at hstab
    rw [hstab, ← closureClass_conj Z S, snoc_snoc_comp_toPerm_natGen, map_mul (FreeGroup.lift _),
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, lastLoop_castSucc,
      lastLoop_of_succ_eq (k := Fin.last m) rfl, Fin.val_last, hZ]
    congr 1
    simp only [pow_two, S]
    group
  exact hright.symm.trans (h.symm.trans hleft)

/-- A strand framed `η = ±1` that turns once around `a` and once around the last strand is a full
twist of the two against it. -/
theorem closureClass_pairCircle (X : BraidGroup (m + 1)) (hX : toPerm X = 1) (a : Fin m)
    (φ : Fin m → ℤ) (f : ℤ) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    closureClass (inclusion (m + 1).le_succ (X * lastLoop m a ^ η) *
        FreeGroup.lift (lastLoop (m + 1))
          (FreeGroup.of a.castSucc * FreeGroup.of (Fin.last m)))
        (Fin.snoc (Fin.snoc (fun p => φ p + if p = a then η else 0) (f + η)) η) =
      closureClass X (Fin.snoc φ f) := by
  rcases hη with rfl | rfl
  · rw [zpow_one]
    exact closureClass_pairCircle_one X hX a φ f
  · rw [zpow_neg_one,
      closureClass_pairCircle_neg _ (by simp [hX, toPerm_lastLoop]) a φ f, inv_mul_cancel_right]

/-- A circle around one strand: a pure braid has the class of a braid with one more strand, framed
`η`, linking `a` once, with the number of `a` raised by `η`. -/
theorem exists_twistCircle (a : Fin n) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    ∃ E : pureBraidGroup (n + 1),
      (∀ (x : pureBraidGroup n) (φ : Fin n → ℤ), closureClass (x : BraidGroup n) φ =
        closureClass ((E * pureInclusion n x : pureBraidGroup (n + 1)) : BraidGroup (n + 1))
          (Fin.snoc (fun p => φ p + if p = a then η else 0) η)) ∧
      (∀ v, v ≠ a.castSucc → v ≠ Fin.last n → forgetStrand v E = E) ∧
      ∀ z, crossingCount (E : BraidGroup (n + 1)) id z =
        if s(a.castSucc, Fin.last n) = z then 2 else 0 := by
  refine ⟨pureLoop n (FreeGroup.of a), fun x φ => ?_, fun v hv hl => ?_,
    crossingCount_band (isBand_pureLoop_of a)⟩
  · rw [Subgroup.coe_mul, coe_pureInclusion, coe_pureLoop, FreeGroup.lift_apply_of,
      ← closureClass_mul_comm _ (toPerm_lastLoop _ a),
      closureClass_meridianCircle _ x.2 a φ hη]
  · rw [forgetStrand_pureLoop_of, if_neg (by tauto)]

/-- A circle around two strands: a pure braid has the class of a braid with one more strand, framed
`η`, linking `a` and `b` once, with the numbers of `a` and `b` and their linking number raised by
`η`. -/
theorem exists_twistCircle_pair {a b : Fin n} (hab : a ≠ b) {η : ℤ} (hη : η = 1 ∨ η = -1) :
    ∃ E : pureBraidGroup (n + 1),
      (∀ (x : pureBraidGroup n) (φ : Fin n → ℤ), closureClass (x : BraidGroup n) φ =
        closureClass ((E * pureInclusion n x : pureBraidGroup (n + 1)) : BraidGroup (n + 1))
          (Fin.snoc (fun p => φ p + if p = a ∨ p = b then η else 0) η)) ∧
      (∀ v, v ≠ a.castSucc → v ≠ b.castSucc → v ≠ Fin.last n → forgetStrand v E = E) ∧
      ∀ z, crossingCount (E : BraidGroup (n + 1)) id z =
        (if s(a.castSucc, Fin.last n) = z then 2 else 0) +
          (if s(b.castSucc, Fin.last n) = z then 2 else 0) +
            η * if s(a.castSucc, b.castSucc) = z then 2 else 0 := by
  obtain _ | m := n
  · exact a.elim0
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hab
  set g := toLast m b
  set G := inclusion (m + 1).le_succ g with hG
  set L : pureBraidGroup (m + 2) := pureLoop (m + 1)
    (FreeGroup.of j.castSucc * FreeGroup.of (Fin.last m)) with hL
  set P : pureBraidGroup (m + 2) := pureInclusion (m + 1) (pureLoop m (FreeGroup.of j)) with hP
  set E₀ := P ^ η * L with hE₀
  set E := conjPureHom G⁻¹ E₀ with hE
  refine ⟨E, fun x φ => ?_, fun v hva hvb hvl => ?_, fun z => ?_⟩
  · have hx : G⁻¹ * ((E₀ * pureInclusion (m + 1) (conjPureHom g x) : pureBraidGroup (m + 2)) :
        BraidGroup (m + 2)) * G =
        ((E * pureInclusion (m + 1) x : pureBraidGroup (m + 2)) : BraidGroup (m + 2)) := by
      simp only [hE, hG, Subgroup.coe_mul, coe_conjPure, coe_pureInclusion, map_mul, map_inv,
        inv_inv]
      group
    have hφ : (Fin.snoc (Fin.snoc (fun p => (φ ∘ b.succAbove) p + if p = j then η else 0)
        (φ b + η)) η : Fin (m + 2) → ℤ) ∘ toPerm G =
        Fin.snoc (fun p => φ p + if p = b.succAbove j ∨ p = b then η else 0) η := by
      rw [hG, snoc_comp_toPerm_inclusion]
      congr 1
      funext p
      rcases eq_or_ne p b with rfl | hp
      · simp [g, toPerm_toLast]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp
        simp [g, toPerm_toLast_succAbove, hp]
    have hφ₀ : (Fin.snoc (φ ∘ b.succAbove) (φ b) : Fin (m + 1) → ℤ) ∘ toPerm g = φ := by
      funext p
      rcases eq_or_ne p b with rfl | hp
      · simp [g, toPerm_toLast]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp
        simp [g, toPerm_toLast_succAbove]
    have hy := closureClass_pairCircle _ (conjPureHom g x).2 j (φ ∘ b.succAbove) (φ b) hη
    rw [← hx, ← hφ, closureClass_conj, Subgroup.coe_mul,
      ← closureClass_mul_comm _ E₀.2, hE₀, Subgroup.coe_mul, SubgroupClass.coe_zpow, hP, hL,
      coe_pureInclusion, coe_pureInclusion, coe_pureLoop, coe_pureLoop, ← map_zpow, ← mul_assoc,
      ← map_mul, FreeGroup.lift_apply_of, hy]
    conv_lhs => rw [← hφ₀,
      show (x : BraidGroup (m + 1)) = g⁻¹ * (conjPureHom g x : BraidGroup (m + 1)) * g by
        rw [coe_conjPure]; group]
    rw [closureClass_conj]
  · obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.2 hvl
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (fun e => hvb (congrArg Fin.castSucc e))
    have hij : i ≠ j := fun e => hva (by rw [e])
    obtain ⟨g', hg'⟩ := exists_toLast_mul_fromLast_succAbove b i
    have h : G * fromLast (m + 1) (b.succAbove i).castSucc =
        fromLast (m + 1) i.castSucc.castSucc *
          inclusion (m + 1).le_succ (inclusion m.le_succ g') := by
      simp only [Fin.val_castSucc]
      rw [fromLast_succ (by omega), fromLast_succ (by omega), hG, ← mul_assoc, ← map_mul, hg',
        map_mul, mul_assoc, mul_assoc, inclusion_inclusion]
      exact congrArg _ (inclusion_commute_natGen _ le_rfl g').eq
    have hf := forgetStrand_conjPure h E
    have hback : conjPureHom G E = E₀ := Subtype.ext (by
      rw [coe_conjPure, hE, coe_conjPure, inv_inv]; group)
    have hfix : forgetStrand i.castSucc.castSucc E₀ = E₀ := by
      rw [hE₀, map_mul, map_zpow, hP, forgetStrand_pureInclusion, hL, map_mul, map_mul,
        forgetStrand_pureLoop_of, forgetStrand_pureLoop_of, forgetStrand_pureLoop_of,
        if_neg (by simp [hij]), if_neg (by simp [hij]), if_neg (by simp [Fin.ext_iff]; omega)]
    rw [hback, hfix, ← hback] at hf
    refine Subtype.ext ?_
    simpa [coe_conjPure] using congrArg Subtype.val hf.symm
  · have hga : toPerm G⁻¹ j.castSucc.castSucc = (b.succAbove j).castSucc := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hG, toPerm_inclusion_castSucc,
        toPerm_toLast_succAbove]
    have hgb : toPerm G⁻¹ (Fin.last m).castSucc = b.castSucc := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hG, toPerm_inclusion_castSucc,
        toPerm_toLast]
    have hgl : toPerm G⁻¹ (Fin.last (m + 1)) = Fin.last (m + 1) := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hG, toPerm_inclusion_last]
    have h₀ := ((isBand_pureLoop_of j).pureInclusion).conj_of_eq G⁻¹ (conjPureHom G⁻¹ P)
      (coe_conjPure _ _)
    have h₁ := (isBand_pureLoop_of j.castSucc).conj_of_eq G⁻¹ (conjPureHom G⁻¹ _) (coe_conjPure _ _)
    have h₂ := (isBand_pureLoop_of (Fin.last m)).conj_of_eq G⁻¹ (conjPureHom G⁻¹ _)
      (coe_conjPure _ _)
    rw [hga, hgb] at h₀
    rw [hga, hgl] at h₁
    rw [hgb, hgl] at h₂
    rw [hE, hE₀, map_mul, map_zpow, hL, map_mul, map_mul, crossingCount_coe_mul,
      crossingCount_coe_mul, crossingCount_band h₁, crossingCount_band h₂]
    rcases hη with rfl | rfl
    · rw [zpow_one, crossingCount_band h₀]
      ring
    · rw [zpow_neg_one, crossingCount_coe_inv, crossingCount_band h₀]
      ring

end Canon.BraidGroup

end
