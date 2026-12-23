import Canon.Bridge.Proofs.Manifold3.Ohtsuki.Destabilise
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitLift

/-!
# Purification natural in passengers

A braid that fixes its first `m` positions, with numbers constant on its cycles, has for every
pure braid on these positions inserted behind it, and for all numbers there, the class of one pure
braid with the same insertion. Half turns of two strands of one component are shifted away and
the component is destabilised, each time at the cost of a meridian pair framed `0`.

## Main results

* `Canon.BraidGroup.exists_pure_purification`
-/

noncomputable section

open Function

namespace Canon.BraidGroup

variable {m n N N' : ℕ}

/-- Two braids with numbers have one class for all pure passengers and their numbers. -/
def PassengerEquiv (h : m ≤ n) (hN : m ≤ N) (β : BraidGroup n) (φ : Fin n → ℤ) (γ : BraidGroup N)
    (ψ : Fin N → ℤ) : Prop :=
  ∀ (χ : Fin m → ℤ) (z : pureBraidGroup m),
    closureClass (β * inclusion h (z : BraidGroup m)) (extend (Fin.castLE h) χ φ) =
      closureClass (γ * inclusion hN (z : BraidGroup m)) (extend (Fin.castLE hN) χ ψ)

/-- The equivalence with passengers is transitive. -/
theorem PassengerEquiv.trans {h : m ≤ n} {hN : m ≤ N} {hN' : m ≤ N'} {β : BraidGroup n}
    {φ : Fin n → ℤ} {γ : BraidGroup N} {ψ : Fin N → ℤ} {δ : BraidGroup N'} {ω : Fin N' → ℤ}
    (e : PassengerEquiv h hN β φ γ ψ) (e' : PassengerEquiv hN hN' γ ψ δ ω) :
    PassengerEquiv h hN' β φ δ ω :=
  fun χ z => (e χ z).trans (e' χ z)

/-- The passengers keep their positions. -/
def FixesPassengers (m : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ p : Fin n, (p : ℕ) < m → σ p = p

/-- A permutation fixing the passengers keeps the other positions among themselves. -/
theorem FixesPassengers.le_apply {σ : Equiv.Perm (Fin n)} (hσ : FixesPassengers m σ) {p : Fin n}
    (hp : m ≤ (p : ℕ)) : m ≤ (σ p : ℕ) := by
  by_contra hlt
  push Not at hlt
  have := σ.injective (hσ (σ p) hlt)
  omega

/-- The numbers at the passengers are the given ones. -/
theorem extend_castLE_of_lt (h : m ≤ n) (χ : Fin m → ℤ) (φ : Fin n → ℤ) {p : Fin n}
    (hp : (p : ℕ) < m) : extend (Fin.castLE h) χ φ p = χ ⟨p, hp⟩ :=
  (Fin.castLE_injective h).extend_apply χ φ ⟨p, hp⟩

/-- The numbers at the other positions are the given ones there. -/
theorem extend_castLE_of_le (h : m ≤ n) (χ : Fin m → ℤ) (φ : Fin n → ℤ) {p : Fin n}
    (hp : m ≤ (p : ℕ)) : extend (Fin.castLE h) χ φ p = φ p :=
  extend_apply' _ _ _ fun ⟨q, hq⟩ => by
    have := congrArg Fin.val hq
    simp only [Fin.val_castLE] at this
    omega

/-- Appending a number commutes with putting in those of the passengers. -/
theorem snoc_extend_castLE (h : m ≤ n) (χ : Fin m → ℤ) (φ : Fin n → ℤ) (a : ℤ) :
    Fin.snoc (extend (Fin.castLE h) χ φ) a =
      extend (Fin.castLE (h.trans n.le_succ)) χ (Fin.snoc φ a) := by
  funext p
  induction p using Fin.lastCases with
  | last => rw [Fin.snoc_last, extend_castLE_of_le _ _ _ (by simpa using h), Fin.snoc_last]
  | cast p =>
    rw [Fin.snoc_castSucc]
    rcases lt_or_ge (p : ℕ) m with hp | hp
    · rw [extend_castLE_of_lt _ _ _ hp, extend_castLE_of_lt _ _ _ (p := p.castSucc) hp]
      rfl
    · rw [extend_castLE_of_le _ _ _ hp, extend_castLE_of_le _ _ _ (p := p.castSucc) hp,
        Fin.snoc_castSucc]

/-- A permutation fixing the passengers acts on the other numbers alone. -/
theorem extend_castLE_comp {σ : Equiv.Perm (Fin n)} (hσ : FixesPassengers m σ) (h : m ≤ n)
    (χ : Fin m → ℤ) (φ : Fin n → ℤ) :
    extend (Fin.castLE h) χ φ ∘ σ = extend (Fin.castLE h) χ (φ ∘ σ) := by
  funext p
  rw [comp_apply]
  rcases lt_or_ge (p : ℕ) m with hp | hp
  · rw [hσ p hp, extend_castLE_of_lt _ _ _ hp, extend_castLE_of_lt _ _ _ hp]
  · rw [extend_castLE_of_le _ _ _ (hσ.le_apply hp), extend_castLE_of_le _ _ _ hp, comp_apply]

/-- Conjugation by a braid off the passengers. -/
theorem passengerEquiv_conj (h : m ≤ n) (β : BraidGroup n) (φ : Fin n → ℤ) {g : BraidGroup n}
    (hg : g ∈ upperSubgroup n m) :
    PassengerEquiv h h β φ (g⁻¹ * β * g) (φ ∘ toPerm g) := fun χ z => by
  have hc : Commute (inclusion h (z : BraidGroup m)) g :=
    commute_inclusion h (fun a ha => by
      rw [natGen_of_lt (show a < n - 1 by omega)]
      exact (commute_of_mem_upper hg (i := ⟨a, by omega⟩) (by show a + 2 ≤ m; omega)).symm) _
  rw [← closureClass_conj (β * inclusion h (z : BraidGroup m)) g,
    extend_castLE_comp (fun p hp => toPerm_fixes_of_mem_upper hg hp)]
  congr 1
  simp only [mul_assoc]
  rw [hc.eq]

/-- The permutation of a braid with straight strands added moves as many positions. -/
theorem card_support_inclusion (h : n ≤ N) (β : BraidGroup n) :
    (toPerm (inclusion h β)).support.card = (toPerm β).support.card := by
  rw [show (toPerm (inclusion h β)).support = (toPerm β).support.map (Fin.castLEEmb h) from ?_,
    Finset.card_map]
  ext p
  simp only [Equiv.Perm.mem_support, Finset.mem_map, Fin.castLEEmb_apply]
  rcases lt_or_ge (p : ℕ) n with hp | hp
  · obtain ⟨q, rfl⟩ : ∃ q : Fin n, Fin.castLE h q = p := ⟨⟨p, hp⟩, rfl⟩
    simp [(toPerm_inclusion_apply h β).1, (Fin.castLE_injective h).eq_iff]
  · refine iff_of_false (fun e => e ((toPerm_inclusion_apply h β).2 p hp)) ?_
    rintro ⟨q, -, rfl⟩
    simp at hp
    omega

/-- The count of a braid among the strands it is made of. -/
theorem crossingCount_inclusion_castSucc (β : BraidGroup n) (a b : Fin n) :
    crossingCount (inclusion n.le_succ β) id s(a.castSucc, b.castSucc) =
      crossingCount β id s(a, b) := by
  rw [crossingCount_inclusion, Function.id_comp]
  exact crossingCount_comp β id (Fin.castSucc_injective n) s(a, b)

/-- The word without the last generator. -/
def eraseLast : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin n) :=
  FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)

/-- Erasing the last letter keeps the exponents of the others. -/
theorem loopExponent_eraseLast (u : FreeGroup (Fin (n + 1))) (j : Fin n) :
    (loopExponent (eraseLast u)).toAdd j = (loopExponent u).toAdd j.castSucc := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of k =>
    rw [eraseLast, FreeGroup.lift_apply_of]
    induction k using Fin.lastCases with
    | last => simp [(Fin.castSucc_ne_last j)]
    | cast k => simp [Pi.single_apply]
  | inv_of k ih => simp_all
  | mul x y hx hy => simp_all

/-- A loop of the last strand of `s * ιX * L(u)` whose exponent at the neighbour is `0` or `-1`
leaves with the last strand. -/
theorem exists_passengerEquiv_of_exponent (h : m ≤ n) (X : BraidGroup (n + 1))
    (u : FreeGroup (Fin (n + 1)))
    (ha : (loopExponent u).toAdd (Fin.last n) = 0 ∨ (loopExponent u).toAdd (Fin.last n) = -1)
    (φ : Fin (n + 2) → ℤ) {β : BraidGroup (n + 2)}
    (hβ : β = natGen (n + 2) n * inclusion (n + 1).le_succ X *
      FreeGroup.lift (lastLoop (n + 1)) u)
    (hfix : FixesPassengers m (toPerm β)) (hφ : ∀ p, φ (toPerm β p) = φ p) :
    ∃ (γ : BraidGroup (n + 3)) (ψ : Fin (n + 3) → ℤ), FixesPassengers m (toPerm γ) ∧
      (∀ p, ψ (toPerm γ p) = ψ p) ∧
      (toPerm γ).support.card < (toPerm β).support.card ∧
      PassengerEquiv (show m ≤ n + 2 by omega) (show m ≤ n + 3 by omega) β φ γ ψ := by
  set a := (loopExponent u).toAdd (Fin.last n) with ha'
  set s := natGen (n + 2) n with hs
  set ι := inclusion (n + 1).le_succ with hι
  set L := FreeGroup.lift (lastLoop (n + 1))
  set l := FreeGroup.lift (lastLoop n) (eraseLast u) with hl
  set v := FreeGroup.of (Fin.last n) ^ a * FreeGroup.map Fin.castSucc (eraseLast u) with hv
  have hc : u * v⁻¹ ∈ commutator (FreeGroup (Fin (n + 1))) := by
    refine mul_inv_mem_commutator_of_loopExponent
      (Multiplicative.toAdd.injective (funext fun j => ?_))
    rw [hv, map_mul, map_zpow, toAdd_mul, toAdd_zpow, loopExponent_of,
      loopExponent_map_castSucc]
    induction j using Fin.lastCases with
    | last => simp [ha']
    | cast j => simp [loopExponent_eraseLast]
  have he : 2 * a + 1 = 1 ∨ 2 * a + 1 = -1 := by omega
  obtain ⟨P, hP, hPX⟩ := exists_closureClass_destab_loop hc he
  have hπs : toPerm s = Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
    simpa using toPerm_natGen_zpow_of_eq (n := n) (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
  have hπ : toPerm β = toPerm s * toPerm (ι X) := by
    rw [hβ, map_mul, map_mul, toPerm_lift_lastLoop, mul_one]
  have hπL : toPerm β (Fin.last (n + 1)) = (Fin.last n).castSucc := by
    rw [hπ, Equiv.Perm.mul_apply, toPerm_inclusion_last, hπs, Equiv.swap_apply_right]
  have hφs : ∀ p, φ (toPerm s p) = φ p := fun p => by
    have e := hπL ▸ hφ (Fin.last (n + 1))
    rw [hπs, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁, e]
    · rw [h₂, e]
    · rfl
  have hφX : ∀ p, φ (toPerm (ι X) p) = φ p := fun p => by
    have := hφ p
    rw [hπ, Equiv.Perm.mul_apply] at this
    rw [← hφs]
    exact this
  have hfixX : FixesPassengers m (toPerm (ι X)) := fun p hp => by
    refine (toPerm s).injective ((Equiv.Perm.mul_apply _ _ _).symm.trans ?_)
    rw [← hπ, hfix p hp, hπs, Equiv.swap_apply_of_ne_of_ne] <;>
      exact Fin.ne_of_val_ne (by simp; omega)
  set X₂ := inclusion (show n + 1 ≤ n + 3 by omega) X with hX₂
  set l₂ := inclusion (show n + 1 ≤ n + 3 by omega) l with hl₂
  have hl₂p : toPerm l₂ = 1 := toPerm_inclusion _ _ (toPerm_lift_lastLoop _)
  have hX₂castSucc : ∀ p : Fin (n + 1),
      toPerm X₂ p.castSucc.castSucc = (toPerm X p).castSucc.castSucc := fun p =>
    (toPerm_inclusion_apply (show n + 1 ≤ n + 3 by omega) X).1 p
  have hγπ : toPerm (X₂ * P * l₂) = toPerm X₂ := by
    rw [map_mul, map_mul, hP.1, hl₂p, mul_one, mul_one]
  refine ⟨X₂ * P * l₂, Fin.snoc (Fin.snoc (φ ∘ Fin.castSucc) 0) 0, ?_, ?_, ?_, fun χ z => ?_⟩
  · intro p hp
    rw [hγπ]
    obtain ⟨q, rfl⟩ : ∃ q : Fin (n + 1), q.castSucc.castSucc = p := ⟨⟨p, by omega⟩, rfl⟩
    have := hfixX q.castSucc hp
    rw [hι, toPerm_inclusion_castSucc, (Fin.castSucc_injective _).eq_iff] at this
    rw [hX₂castSucc, this]
  · intro p
    rw [hγπ]
    induction p using Fin.lastCases with
    | last => rw [(toPerm_inclusion_apply _ X).2 _ (by simp)]
    | cast p =>
      induction p using Fin.lastCases with
      | last => rw [(toPerm_inclusion_apply _ X).2 _ (by simp)]
      | cast p =>
        rw [hX₂castSucc]
        simp only [Fin.snoc_castSucc, comp_apply]
        simpa [hι, toPerm_inclusion_castSucc] using hφX p.castSucc
  · rw [hγπ, card_support_inclusion, ← card_support_inclusion (n + 1).le_succ]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨Fin.last (n + 1), ?_, ?_⟩)
    · intro p hp
      rw [Equiv.Perm.mem_support] at hp ⊢
      intro e
      rw [hπ, Equiv.Perm.mul_apply, hπs, Equiv.swap_apply_eq_iff] at e
      have hL : toPerm (ι X) (Fin.last (n + 1)) = Fin.last (n + 1) := toPerm_inclusion_last _ _
      rcases eq_or_ne p (Fin.last (n + 1)) with rfl | hp'
      · exact hp hL
      rcases eq_or_ne p (Fin.last n).castSucc with rfl | hp''
      · rw [Equiv.swap_apply_left] at e
        exact hp' ((toPerm (ι X)).injective (e.trans hL.symm))
      · rw [Equiv.swap_apply_of_ne_of_ne hp'' hp'] at e
        exact hp e
    · rw [Equiv.Perm.mem_support, hπL]
      exact Fin.castSucc_ne_last _
    · rw [Equiv.Perm.notMem_support]
      exact toPerm_inclusion_last _ _
  -- the class
  set Φ := extend (Fin.castLE (show m ≤ n + 2 by omega)) χ φ with hΦ
  set z₁ := inclusion (show m ≤ n + 1 by omega) (z : BraidGroup m) with hz₁
  set W := l * z₁ * X with hW
  have hz₁p : toPerm z₁ = 1 := toPerm_inclusion _ _ z.2
  have hlp : toPerm l = 1 := toPerm_lift_lastLoop _
  have hιW : toPerm (ι W) = toPerm (ι X) := by
    rw [hW, map_mul, map_mul, map_mul, map_mul, hι, toPerm_inclusion _ _ hlp,
      toPerm_inclusion _ _ hz₁p, one_mul, one_mul]
  have hΦW : Φ ∘ toPerm (ι W) = Φ := by
    rw [hιW, hΦ, extend_castLE_comp hfixX]
    exact congrArg _ (funext hφX)
  have hzι : inclusion (show m ≤ n + 2 by omega) (z : BraidGroup m) = ι z₁ := by
    rw [hι, hz₁, inclusion_inclusion]
  have hzs : Commute (ι z₁) s := by
    rw [← hzι]
    exact inclusion_commute_natGen _ h _
  have hLu : L u = L (u * v⁻¹) * s ^ (2 * a) * (s * ι l * s⁻¹) := by
    have hs2 : L (FreeGroup.of (Fin.last n)) = s ^ (2 : ℤ) := by
      rw [FreeGroup.lift_apply_of, lastLoop_of_succ_eq rfl, zpow_ofNat]
      rfl
    have hlo : L (FreeGroup.map Fin.castSucc (eraseLast u)) = s * ι l * s⁻¹ := by
      rw [← outerLoop_eq_lift, outerLoop_eq_conj]
    rw [show L u = L (u * v⁻¹) * L v by rw [← map_mul, inv_mul_cancel_right], hv,
      map_mul L (_ ^ a), map_zpow, hs2, hlo, ← zpow_mul]
    simp only [mul_assoc]
  have hΦs : Φ = Fin.snoc (Φ ∘ Fin.castSucc) ((Φ ∘ Fin.castSucc) (Fin.last n)) := by
    funext p
    induction p using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, comp_apply, hΦ, extend_castLE_of_le _ _ _ (by simp; omega),
        extend_castLE_of_le _ _ _ (by simp; omega), ← hφs (Fin.last (n + 1)), hπs,
        Equiv.swap_apply_right]
    | cast p => rw [Fin.snoc_castSucc]; rfl
  calc closureClass (β * inclusion (show m ≤ n + 2 by omega) (z : BraidGroup m)) Φ
      = closureClass (ι z₁ * s * ι X * L u) Φ := by
        rw [hzι, closureClass_mul_comm _ (show toPerm (ι z₁) =
            1 from toPerm_inclusion _ _ hz₁p), hβ]
        simp only [mul_assoc]
    _ = closureClass (L u * (ι z₁ * s * ι X)) Φ :=
        closureClass_mul_comm _ (toPerm_lift_lastLoop _) _
    _ = closureClass (L (u * v⁻¹) * s ^ (2 * a + 1) * ι W) Φ := by
        rw [hLu, hW, map_mul ι, map_mul ι, hzs.eq, zpow_add, zpow_one]
        simp only [mul_assoc, inv_mul_cancel_left]
    _ = closureClass (ι W * L (u * v⁻¹) * s ^ (2 * a + 1)) Φ := by
        conv_lhs => rw [← hΦW]
        rw [← closureClass_conj (ι W * L (u * v⁻¹) * s ^ (2 * a + 1)) (ι W)]
        congr 1
        group
    _ = closureClass (inclusion (n + 2).le_succ (ι W) * P)
          (Fin.snoc (Fin.snoc (Φ ∘ Fin.castSucc) 0) 0) := by
        conv_lhs => rw [hΦs]
        exact hPX W _
    _ = closureClass (X₂ * P * l₂ * inclusion (show m ≤ n + 3 by omega) (z : BraidGroup m))
          (extend (Fin.castLE (show m ≤ n + 3 by omega)) χ
            (Fin.snoc (Fin.snoc (φ ∘ Fin.castSucc) 0) 0)) := by
        have hΦc : Φ ∘ Fin.castSucc =
            extend (Fin.castLE (show m ≤ n + 1 by omega)) χ (φ ∘ Fin.castSucc) := by
          funext p
          rw [comp_apply, hΦ]
          rcases lt_or_ge (p : ℕ) m with hp | hp
          · rw [extend_castLE_of_lt _ _ _ (p := p.castSucc) hp, extend_castLE_of_lt _ _ _ hp]
            rfl
          · rw [extend_castLE_of_le _ _ _ (p := p.castSucc) hp, extend_castLE_of_le _ _ _ hp]
            rfl
        rw [hΦc, snoc_extend_castLE, snoc_extend_castLE, mul_assoc (X₂ * P),
          closureClass_mul_comm (X₂ * P) (by
            rw [map_mul, hl₂p, toPerm_inclusion _ _ z.2, mul_one])]
        simp only [hW, hι, hz₁, hX₂, hl₂, map_mul, inclusion_inclusion, mul_assoc]

/-- The exponent of the loop at the neighbour is shifted by one. -/
theorem exists_passengerEquiv_shift (h : m ≤ n) (X : BraidGroup (n + 1))
    (u : FreeGroup (Fin (n + 1))) {e : ℤ} (he : e = 1 ∨ e = -1)
    (φ : Fin (n + 2) → ℤ) {β : BraidGroup (n + 2)}
    (hβ : β = natGen (n + 2) n * inclusion (n + 1).le_succ X *
      FreeGroup.lift (lastLoop (n + 1)) u)
    (hfix : FixesPassengers m (toPerm β)) (hφ : ∀ p, φ (toPerm β p) = φ p) :
    ∃ (X' : BraidGroup (n + 3)) (u' : FreeGroup (Fin (n + 3))) (γ : BraidGroup (n + 4))
      (ψ : Fin (n + 4) → ℤ),
      γ = natGen (n + 4) (n + 2) * inclusion (n + 3).le_succ X' *
        FreeGroup.lift (lastLoop (n + 3)) u' ∧
      (loopExponent u').toAdd (Fin.last (n + 2)) = (loopExponent u).toAdd (Fin.last n) - e ∧
      FixesPassengers m (toPerm γ) ∧ (∀ p, ψ (toPerm γ p) = ψ p) ∧
      (toPerm γ).support.card = (toPerm β).support.card ∧
      PassengerEquiv (show m ≤ n + 2 by omega) (show m ≤ n + 4 by omega) β φ γ ψ := by
  set v := u * FreeGroup.of (Fin.last n) ^ (-e) with hv
  set s := natGen (n + 2) n with hs
  set ι := inclusion (n + 1).le_succ
  set L := FreeGroup.lift (lastLoop (n + 1))
  set Y := s * ι X * L v with hY
  have hπY : toPerm Y = toPerm β := by
    rw [hY, hβ]; simp only [map_mul, L, toPerm_lift_lastLoop]
  have hYβ : Y * s ^ (2 * e) = β := by
    rw [hY, hv, map_mul, map_zpow, FreeGroup.lift_apply_of, lastLoop_of_succ_eq rfl, hβ, zpow_neg,
      zpow_mul, zpow_ofNat]
    simp [mul_assoc, s, ι, L]
  have hπL : toPerm Y (Fin.last (n + 1)) = (Fin.last n).castSucc := by
    rw [hY, map_mul, map_mul, toPerm_lift_lastLoop, mul_one, Equiv.Perm.mul_apply,
      toPerm_inclusion_last, hs, toPerm_natGen _ n.lt_succ_self]
    exact Equiv.swap_apply_right _ _
  obtain ⟨P, hP, hPz⟩ := exists_closureClass_shift Y hπL he
  set ι₂ := inclusion (show n + 2 ≤ n + 4 by omega)
  set a := natGen (n + 4) n with ha
  set r := natGen (n + 4) (n + 1) with hr
  set t := natGen (n + 4) (n + 2) with ht
  set A := natGen (n + 3) n * natGen (n + 3) (n + 1) with hA
  set ι₃ := inclusion (n + 3).le_succ
  set g := r * t * ι₃ A with hg
  have hA' : ι₃ A = a * r := by
    rw [hA, map_mul, inclusion_natGen _ (show n < n + 3 - 1 by omega),
      inclusion_natGen _ (show n + 1 < n + 3 - 1 by omega)]
  have hgmem : g ∈ upperSubgroup (n + 4) m := by
    have : ∀ i, m ≤ i → i < n + 3 → natGen (n + 4) i ∈ upperSubgroup (n + 4) m := fun i hi hi' => by
      rw [natGen_of_lt (show i < n + 4 - 1 by omega)]
      exact Subgroup.subset_closure ⟨_, hi, rfl⟩
    rw [hg, hA']
    exact mul_mem (mul_mem (this _ (by omega) (by omega)) (this _ (by omega) (by omega)))
      (mul_mem (this _ h (by omega)) (this _ (by omega) (by omega)))
  have hga : g⁻¹ * a * g = t := by
    have har : a * r * a = r * a * r := natGen_braid (by omega)
    have hrt : r * t * r = t * r * t := natGen_braid (by omega)
    have hat : t * a = a * t := (commute_natGen (Or.inr le_rfl)).eq
    have h₁ : a * (r * t * a * r) = r * t * a * r * t := by
      calc a * (r * t * a * r) = a * r * (t * a) * r := by group
        _ = (a * r * a) * (t * r) := by rw [hat]; group
        _ = r * a * (r * t * r) := by rw [har]; group
        _ = r * (a * t) * (r * t) := by rw [hrt]; group
        _ = _ := by rw [← hat]; group
    rw [hg, hA']
    calc _ = (r * t * a * r)⁻¹ * (a * (r * t * a * r)) := by group
      _ = t := by rw [h₁]; group
  set X' := A⁻¹ * inclusion (show n + 1 ≤ n + 3 by omega) X * A with hX'
  have hgX : g⁻¹ * inclusion (show n + 1 ≤ n + 4 by omega) X * g = ι₃ X' := by
    have hc : Commute (inclusion (show n + 1 ≤ n + 4 by omega) X) (r * t) :=
      (inclusion_commute_natGen _ le_rfl X).mul_right (inclusion_commute_natGen _ (by omega) X)
    rw [hX', map_mul, map_mul, map_inv, inclusion_inclusion, hg, mul_inv_rev,
      mul_assoc (ι₃ A)⁻¹, mul_assoc (ι₃ A)⁻¹, mul_assoc ((r * t)⁻¹),
      ← mul_assoc (inclusion _ X) (r * t), hc.eq]
    group
  set q := ι₂ (L v) * P with hq
  have hLp : toPerm (ι₂ (L v)) = 1 := toPerm_inclusion _ _ (toPerm_lift_lastLoop _)
  have hqp : toPerm q = 1 := by rw [hq, map_mul, hLp, hP.1, one_mul]
  have hq'p : toPerm (g⁻¹ * q * g) = 1 := by simp [hqp]
  obtain ⟨b, u', hbu⟩ := exists_eq_inclusion_mul_loop (g := g⁻¹ * q * g) (by rw [hq'p]; rfl)
  have hb : toPerm b = 1 := toPerm_eq_one_of_inclusion_mul_loop (hbu ▸ hq'p)
  have hgγ : g⁻¹ * (ι₂ Y * P) * g =
      t * ι₃ (X' * b) * FreeGroup.lift (lastLoop (n + 3)) u' := by
    calc g⁻¹ * (ι₂ Y * P) * g
        = (g⁻¹ * ι₂ s * g) * (g⁻¹ * ι₂ (ι X) * g) * (g⁻¹ * q * g) := by
          rw [hq, hY, map_mul, map_mul]; group
      _ = _ := by
          rw [show ι₂ s = a from inclusion_natGen _ (by omega), hga,
            show ι₂ (ι X) = inclusion (show n + 1 ≤ n + 4 by omega) X from
              inclusion_inclusion _ _ _, hgX, hbu, map_mul ι₃ X' b]
          simp only [mul_assoc]
          rfl
  set φ₄ : Fin (n + 4) → ℤ := Fin.snoc (Fin.snoc φ 0) 0 with hφ₄
  have hι₂π : toPerm (ι₂ Y * P) = toPerm (ι₂ Y) := by rw [map_mul, hP.1, mul_one]
  refine ⟨X' * b, u', g⁻¹ * (ι₂ Y * P) * g, φ₄ ∘ toPerm g, hgγ, ?_, ?_, ?_, ?_,
    PassengerEquiv.trans (fun χ z => ?_) (passengerEquiv_conj _ _ _ hgmem)⟩
  · -- the exponent
    have hcount := crossingCount_conj_pure g⁻¹ ⟨q, hqp⟩ ⟨g⁻¹ * q * g, hq'p⟩ (by simp)
      s(Fin.last (n + 3), (Fin.last (n + 2)).castSucc)
    dsimp only at hcount
    rw [hbu, crossingCount_mul_of_pure (toPerm_inclusion _ _ hb), crossingCount_inclusion_last,
      (crossingCount_lift_lastLoop u').1, zero_add] at hcount
    have hπg : toPerm g (Fin.last (n + 3)) = (Fin.last (n + 1)).castSucc.castSucc ∧
        toPerm g (Fin.last (n + 2)).castSucc = (Fin.last n).castSucc.castSucc.castSucc := by
      rw [hg, hA', map_mul, map_mul, map_mul, ha, hr, ht,
        toPerm_natGen _ (show n < n + 3 by omega), toPerm_natGen _ (show n + 1 < n + 3 by omega),
        toPerm_natGen _ (show n + 2 < n + 3 by omega)]
      constructor <;>
        simp [Equiv.swap_apply_def, Fin.ext_iff,
          show ¬(n = n + 2 + 1) by omega, show ¬(n = n + 1 + 1) by omega]
    rw [show (⇑(toPerm g⁻¹).symm) = toPerm g by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_symm], Sym2.map_mk, hπg.1, hπg.2,
      hq, crossingCount_mul_of_pure hLp, hP.2 _ _ (by simp) (by simp), add_zero,
      show ι₂ (L v) = inclusion (n + 3).le_succ (inclusion (n + 2).le_succ (L v)) from
        (inclusion_inclusion _ _ _).symm,
      crossingCount_inclusion_castSucc, crossingCount_inclusion_castSucc,
      (crossingCount_lift_lastLoop v).1, hv, map_mul, map_zpow, toAdd_mul, toAdd_zpow,
      loopExponent_of] at hcount
    simp at hcount
    linarith
  · intro p hp
    have hgfix := toPerm_fixes_of_mem_upper hgmem hp
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgfix, hι₂π,
      Equiv.Perm.inv_def, Equiv.symm_apply_eq, hgfix]
    have := (toPerm_inclusion_apply (show n + 2 ≤ n + 4 by omega) Y).1 ⟨p, by omega⟩
    rwa [hπY, hfix _ hp] at this
  · intro p
    have hπγ : toPerm (g⁻¹ * (ι₂ Y * P) * g) = (toPerm g)⁻¹ * toPerm (ι₂ Y) * toPerm g := by
      rw [map_mul, map_mul _ g⁻¹, map_inv, hι₂π]
    rw [hπγ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, comp_apply, comp_apply,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    generalize toPerm g p = p
    induction p using Fin.lastCases with
    | last => rw [(toPerm_inclusion_apply _ Y).2 _ (by simp)]
    | cast p =>
      induction p using Fin.lastCases with
      | last => rw [(toPerm_inclusion_apply _ Y).2 _ (by simp)]
      | cast p =>
        rw [show p.castSucc.castSucc = Fin.castLE (show n + 2 ≤ n + 4 by omega) p from rfl,
          (toPerm_inclusion_apply _ Y).1, hπY]
        exact (show φ₄ (Fin.castLE _ (toPerm β p)) = φ (toPerm β p) by
          simp [hφ₄, show ∀ x : Fin (n + 2),
            Fin.castLE (show n + 2 ≤ n + 4 by omega) x = x.castSucc.castSucc from fun _ =>
                rfl]).trans
          ((hφ p).trans (by simp [hφ₄, show Fin.castLE (show n + 2 ≤ n + 4 by omega) p =
            p.castSucc.castSucc from rfl]))
  · rw [map_mul, map_mul, map_inv, hι₂π, ← card_support_inclusion (show n + 2 ≤ n + 4 by omega) β]
    have e : toPerm (ι₂ Y) = toPerm (ι₂ β) := by
      refine Equiv.ext fun p => ?_
      rcases lt_or_ge (p : ℕ) (n + 2) with hp | hp
      · have := (toPerm_inclusion_apply (show n + 2 ≤ n + 4 by omega) Y).1 ⟨p, hp⟩
        rw [hπY, ← (toPerm_inclusion_apply _ β).1] at this
        exact this
      · rw [(toPerm_inclusion_apply _ Y).2 p hp, (toPerm_inclusion_apply _ β).2 p hp]
    rw [e]
    simpa using Equiv.Perm.card_support_conj (σ := (toPerm g)⁻¹) (τ := toPerm (ι₂ β))
  · have := hPz (inclusion h (z : BraidGroup m)) (toPerm_inclusion _ _ z.2)
      (extend (Fin.castLE (show m ≤ n + 2 by omega)) χ φ)
    rwa [snoc_extend_castLE, snoc_extend_castLE, inclusion_inclusion, inclusion_inclusion,
      hYβ] at this

/-- A braid on which a strand moves has for all passengers the class of one that moves fewer
positions. -/
theorem exists_passengerEquiv_fewer : ∀ (j : ℕ) {n : ℕ} (h : m ≤ n) (X : BraidGroup (n + 1))
    (u : FreeGroup (Fin (n + 1))) (φ : Fin (n + 2) → ℤ) {β : BraidGroup (n + 2)},
    β = natGen (n + 2) n * inclusion (n + 1).le_succ X * FreeGroup.lift (lastLoop (n + 1)) u →
    FixesPassengers m (toPerm β) → (∀ p, φ (toPerm β p) = φ p) →
    (2 * (loopExponent u).toAdd (Fin.last n) + 1).natAbs ≤ 2 * j + 1 →
    ∃ (N : ℕ) (hN : m ≤ N) (γ : BraidGroup N) (ψ : Fin N → ℤ), FixesPassengers m (toPerm γ) ∧
      (∀ p, ψ (toPerm γ p) = ψ p) ∧
      (toPerm γ).support.card < (toPerm β).support.card ∧
      PassengerEquiv (show m ≤ n + 2 by omega) hN β φ γ ψ
  | 0, n, h, X, u, φ, β, hβ, hfix, hφ, hj => by
    obtain ⟨γ, ψ, hγ⟩ := exists_passengerEquiv_of_exponent h X u (by omega) φ hβ hfix hφ
    exact ⟨n + 3, by omega, γ, ψ, hγ⟩
  | j + 1, n, h, X, u, φ, β, hβ, hfix, hφ, hj => by
    by_cases hlow : (2 * (loopExponent u).toAdd (Fin.last n) + 1).natAbs ≤ 2 * j + 1
    · exact exists_passengerEquiv_fewer j h X u φ hβ hfix hφ hlow
    obtain ⟨e, he, hje⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        (2 * ((loopExponent u).toAdd (Fin.last n) - e) + 1).natAbs ≤ 2 * j + 1 := by
      rcases le_or_gt 1 ((loopExponent u).toAdd (Fin.last n)) with ha | ha
      · exact ⟨1, Or.inl rfl, by omega⟩
      · exact ⟨-1, Or.inr rfl, by omega⟩
    obtain ⟨X', u', γ, ψ, hγ, hu', hfix', hψ, hcard, hequiv⟩ :=
      exists_passengerEquiv_shift h X u he φ hβ hfix hφ
    obtain ⟨N, hN, δ, ω, hfix'', hω, hlt, hequiv'⟩ :=
      exists_passengerEquiv_fewer j (show m ≤ n + 2 by omega) X' u' ψ hγ hfix' hψ (hu' ▸ hje)
    exact ⟨N, hN, δ, ω, hfix'', hω, hcard ▸ hlt, hequiv.trans hequiv'⟩

/-- **Purification natural in passengers.** -/
theorem exists_pure_purification {m n : ℕ} (h : m ≤ n) (β : BraidGroup n)
    (hβ : ∀ p : Fin m, toPerm β (Fin.castLE h p) = Fin.castLE h p)
    (φ : Fin n → ℤ) (hφ : ∀ p, φ (toPerm β p) = φ p) :
    ∃ (N : ℕ) (hN : m ≤ N) (q : pureBraidGroup N) (ψ : Fin N → ℤ),
      ∀ (χ : Fin m → ℤ) (z : pureBraidGroup m),
        closureClass (β * inclusion h (z : BraidGroup m)) (extend (Fin.castLE h) χ φ) =
          closureClass ((q : BraidGroup N) * inclusion hN (z : BraidGroup m))
            (extend (Fin.castLE hN) χ ψ) := by
  have hfix : FixesPassengers m (toPerm β) := fun p hp => hβ ⟨p, hp⟩
  clear hβ
  induction hk : (toPerm β).support.card using Nat.strong_induction_on generalizing n β φ with
  | _ k ih =>
  by_cases hπ : toPerm β = 1
  · exact ⟨n, h, ⟨β, hπ⟩, φ, fun χ z => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, toPerm β p ≠ p := by
    by_contra hne
    push Not at hne
    exact hπ (Equiv.ext hne)
  have hpm : m ≤ (p : ℕ) := by
    by_contra hlt
    exact hp (hfix p (by omega))
  have hpm' := hfix.le_apply hpm
  have hne := Fin.val_ne_of_ne hp
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hmn : m ≤ n := by omega
  -- the predecessor of the last position is moved before it
  set K : Fin (n + 2) := (Fin.last n).castSucc
  set L : Fin (n + 2) := Fin.last (n + 1)
  set t := Equiv.swap L p with ht
  have htp : t (toPerm β p) ≠ L := fun e =>
    hp (t.injective (by rw [e, ht, Equiv.swap_apply_right]))
  have hKm : m ≤ (K : ℕ) := by simpa [K] using hmn
  have hLm : m ≤ (L : ℕ) := by simp [L]; omega
  have hswap : ∀ {a b x : Fin (n + 2)}, m ≤ (a : ℕ) → m ≤ (b : ℕ) → (x : ℕ) < m →
      Equiv.swap a b x = x := fun ha hb hx =>
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
  have htm : m ≤ (t (toPerm β p) : ℕ) :=
    FixesPassengers.le_apply (m := m) (fun x hx => hswap hLm hpm hx) hpm'
  obtain ⟨g, hgmem, hg⟩ := exists_upper_toPerm_eq (d := m) (t * Equiv.swap K (t (toPerm β p)))
    fun x hx => by rw [Equiv.Perm.mul_apply, hswap hKm htm hx, hswap hLm hpm hx]
  have hgK : toPerm g K = toPerm β p := by
    rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_left, ht, Equiv.swap_apply_self]
  have hgL : toPerm g L = p := by
    rw [hg, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm htp.symm, ht,
      Equiv.swap_apply_left]
  set γ := g⁻¹ * β * g with hγ
  have hπγ : toPerm γ = (toPerm g)⁻¹ * toPerm β * toPerm g := by
    rw [hγ, map_mul, map_mul, map_inv]
  have hγfix : FixesPassengers m (toPerm γ) := fun x hx => by
    have hgx := toPerm_fixes_of_mem_upper hgmem hx
    rw [hπγ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgx, hfix x hx, Equiv.Perm.inv_def,
      Equiv.symm_apply_eq, hgx]
  have hγφ : ∀ x, (φ ∘ toPerm g) (toPerm γ x) = (φ ∘ toPerm g) x := fun x => by
    rw [hπγ, comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply, hφ, comp_apply]
  have hγL : toPerm γ L = K := by
    rw [hπγ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgL, Equiv.Perm.inv_def,
      Equiv.symm_apply_eq, hgK]
  set s := natGen (n + 2) n with hs
  obtain ⟨X, u, hXu⟩ := exists_eq_inclusion_mul_loop (g := s⁻¹ * γ) (by
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, hγL, hs, toPerm_natGen _ n.lt_succ_self,
      Equiv.swap_inv]
    exact Equiv.swap_apply_left _ _)
  obtain ⟨N, hN, δ, ψ, hδfix, hψ, hlt, hequiv⟩ := exists_passengerEquiv_fewer
    ((loopExponent u).toAdd (Fin.last n)).natAbs hmn X u (φ ∘ toPerm g) (β := γ)
    (by rw [mul_assoc, ← hXu, ← hs, mul_inv_cancel_left]) hγfix hγφ (by omega)
  have hcard : (toPerm γ).support.card = (toPerm β).support.card := by
    rw [hπγ]
    simpa using Equiv.Perm.card_support_conj (σ := (toPerm g)⁻¹) (τ := toPerm β)
  obtain ⟨M, hM, q, ω, hq⟩ := ih _ (hk ▸ hcard ▸ hlt) hN δ ψ hψ hδfix rfl
  exact ⟨M, hM, q, ω, ((passengerEquiv_conj _ β φ hgmem).trans hequiv).trans hq⟩

end Canon.BraidGroup

end
