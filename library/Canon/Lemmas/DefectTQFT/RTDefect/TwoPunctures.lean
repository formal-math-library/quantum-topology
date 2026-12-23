/-
Loops and braids on a sphere with two punctures.
-/
import Canon.Lemmas.Braid.PureGenerators
import Canon.Published3.Braid.ClosedBraidLongitude

/-!
# Spheres with two punctures

A loop on a sphere with two punctures is determined by how often it goes around one of them.  Braids
of the two punctures that keep them are even powers of a crossing.

## Main results

* `DefectTQFT.RTDefect.mem_normalClosure_iff`: the loops that can be contracted.
* `DefectTQFT.RTDefect.exists_zpow_of_toPerm_eq_one`: the braids that keep the punctures.
* `DefectTQFT.RTDefect.turn_sub_turn`: the turns of two strands that stay joined by a wall.
-/

open Braid Published3.closedBraidLongitude

noncomputable section

namespace DefectTQFT.RTDefect

/-- How often a word of loops around two punctures goes around the first more often than around the
second. -/
def winding : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  exponent 0 / exponent 1

theorem winding_of (j : Fin 2) :
    winding (FreeGroup.of j) = Multiplicative.ofAdd (if j = 0 then 1 else -1) := by
  fin_cases j <;> simp [winding, exponent]

/-- A word that goes around none or some of the punctures and then around one of them. -/
theorem winding_ite (p : Prop) [Decidable p] (n : ℕ) (j : Fin 2) (c : ℤ) :
    winding ((if p then 1 else (((List.finRange 2).take n).map FreeGroup.of).prod) *
      FreeGroup.of j ^ c) = Multiplicative.ofAdd
        ((if p then 0 else if n = 1 then 1 else 0) + c * if j = 0 then 1 else -1) := by
  have h : winding (((List.finRange 2).take n).map FreeGroup.of).prod =
      Multiplicative.ofAdd (if n = 1 then 1 else 0) := by
    match n with
    | 0 => simp
    | 1 => simp [List.finRange_succ, winding_of]
    | n + 2 =>
      have e : (List.finRange 2).take (n + 2) = List.finRange 2 := List.take_of_length_le (by simp)
      rw [e]
      simp [List.finRange_succ, winding_of]
  rw [map_mul, map_zpow, winding_of, apply_ite winding, h, map_one, ← ofAdd_zsmul, smul_eq_mul,
    ofAdd_add]
  split_ifs <;> rfl

/-- On the sphere a loop around one of two punctures is one back around the other. -/
theorem mem_normalClosure_iff {x : FreeGroup (Fin 2)} :
    x ∈ Subgroup.normalClosure {((List.finRange 2).map FreeGroup.of).prod} ↔ winding x = 1 := by
  have hp : ((List.finRange 2).map (FreeGroup.of (α := Fin 2))).prod =
      FreeGroup.of 0 * FreeGroup.of 1 := by simp [List.finRange_succ]
  rw [hp]
  constructor
  · intro h
    refine MonoidHom.mem_ker.1 (Subgroup.normalClosure_le_normal ?_ h)
    simp [winding, exponent]
  · intro h
    let N := Subgroup.normalClosure {FreeGroup.of (0 : Fin 2) * FreeGroup.of 1}
    have hN : QuotientGroup.mk' N (FreeGroup.of 0) * QuotientGroup.mk' N (FreeGroup.of 1) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    let F := zpowersHom _ (QuotientGroup.mk' N (FreeGroup.of 0))
    have e : QuotientGroup.mk' N = F.comp winding := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      rw [MonoidHom.comp_apply, winding_of]
      fin_cases j
      · simp [F]
      · simpa [F] using (eq_inv_of_mul_eq_one_right hN)
    refine (QuotientGroup.eq_one_iff x).1 ?_
    exact (DFunLike.congr_fun e x).trans ((congrArg F h).trans (map_one F))

/-- Braids that keep two strands in their places keep this number. -/
theorem winding_artinRepresentation {β : BraidGroup 2} (h : BraidGroup.toPerm 2 β = 1)
    (x : FreeGroup (Fin 2)) : winding (artinRepresentation 2 β x) = winding x := by
  have key (j : Fin 2) := exponent_artinRepresentation (exists_isStrandLongitude β) j x
  rw [h] at key
  exact congrArg₂ (· / ·) (key 0) (key 1)

/-- A word that is a longitude of a strand is the chosen one. -/
theorem strand_eq {n : ℕ} {β : BraidGroup n} {j : Fin n} {U : FreeGroup (Fin n)}
    (h : IsStrandLongitude β j U) : strand β j = U :=
  (existsUnique_isStrandLongitude β j).unique
    (existsUnique_isStrandLongitude β j).choose_spec.1 h

theorem strand_one {n : ℕ} (j : Fin n) : strand (1 : BraidGroup n) j = 1 :=
  strand_eq ⟨by simp, map_one _⟩

/-- Ways are the same without a braid if they go around the ends equally often. -/
theorem mem_normalClosure_one_iff {a a' b b' : FreeGroup (Fin 2)} (j j' : Fin 2) :
    (artinRepresentation 2 1 (a⁻¹ * a'))⁻¹ *
        (strand (1 : BraidGroup 2) j * b⁻¹ * b' * (strand (1 : BraidGroup 2) j')⁻¹) ∈
      Subgroup.normalClosure {((List.finRange 2).map FreeGroup.of).prod} ↔
        winding a * winding b' = winding a' * winding b := by
  rw [mem_normalClosure_iff, map_one, strand_one, strand_one, MulAut.one_apply]
  refine Multiplicative.toAdd.injective.eq_iff.symm.trans
    (Iff.trans ?_ Multiplicative.toAdd.injective.eq_iff)
  simp only [map_mul, map_inv, map_one, toAdd_mul, toAdd_inv, toAdd_one]
  constructor <;> intro h <;> linarith

/-- The ways of the strands of a product of two braids that keep their places. -/
theorem winding_strand_mul {β γ : BraidGroup 2} (hβ : BraidGroup.toPerm 2 β = 1)
    (hγ : BraidGroup.toPerm 2 γ = 1) (j : Fin 2) :
    winding (strand (β * γ) j) = winding (strand β j) * winding (strand γ j) := by
  have hs (β : BraidGroup 2) (j : Fin 2) : IsStrandLongitude β j (strand β j) :=
    (existsUnique_isStrandLongitude β j).choose_spec.1
  have e := strand_eq ((hs γ j).mul (exists_isStrandLongitude β) (hs β _))
  rw [hγ] at e
  refine (congrArg winding e).trans ((map_mul _ _ _).trans ?_)
  rw [winding_artinRepresentation hβ, mul_comm]
  rfl

/-- The ways of the two strands in a pair of crossings. -/
theorem winding_strand_sq (j : Fin 2) :
    winding (strand (BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) j) =
      Multiplicative.ofAdd (if j = 0 then -1 else 1) := by
  have e := strand_eq ((isStrandLongitude_σ (n := 2) (0 : Fin 1) j).mul
    (exists_isStrandLongitude _) (isStrandLongitude_σ (n := 2) (0 : Fin 1) _))
  rw [← sq] at e
  have hσ : BraidGroup.toPerm 2 (BraidGroup.σ (n := 2) (0 : Fin 1)) = Equiv.swap 0 1 :=
    BraidGroup.toPerm_σ_eq_swap (n := 2) (0 : Fin 1)
  have hx (x : FreeGroup (Fin 2)) :
      winding (artinRepresentation 2 (BraidGroup.σ (n := 2) (0 : Fin 1)) x) = (winding x)⁻¹ := by
    have key (j : Fin 2) := exponent_artinRepresentation
      (exists_isStrandLongitude (BraidGroup.σ (n := 2) (0 : Fin 1))) j x
    rw [hσ] at key
    have h₀ := key 0
    have h₁ := key 1
    rw [Equiv.swap_apply_left] at h₀
    rw [Equiv.swap_apply_right] at h₁
    exact (congrArg₂ (· / ·) h₁ h₀).trans (inv_div _ _).symm
  refine (congrArg winding e).trans ((map_mul _ _ _).trans ?_)
  rw [hx, hσ]
  fin_cases j
  · simp [winding, exponent]
  · simp [winding, exponent]

/-- Such a braid has an even number of crossings, and the ways of the two strands around each other
have half this length. -/
theorem exists_zpow_of_toPerm_eq_one {β : BraidGroup 2} (h : BraidGroup.toPerm 2 β = 1) :
    ∃ n : ℤ, (BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) ^ n = β ∧
      winding (strand β 0) = Multiplicative.ofAdd (-n) ∧
      winding (strand β 1) = Multiplicative.ofAdd n := by
  have hb : BraidGroup.toPerm 2 (BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) = 1 :=
    BraidGroup.toPerm_σ_sq _
  have hβ := PureBraidGroup.mem_iff.2 h
  rw [PureBraidGroup.two_eq_zpowers] at hβ
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hβ
  have hA : PureBraidGroup.A (0 : Fin 2) 1 = BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2 :=
    PureBraidGroup.A_adjacent (n := 2) 0
  rw [hA] at hn
  have key (j : Fin 2) :
      winding (strand β j) = Multiplicative.ofAdd (n * if j = 0 then -1 else 1) := by
    let w : PureBraidGroup 2 →* Multiplicative ℤ :=
      MonoidHom.mk' (fun β => winding (strand β.1 j)) fun β γ =>
        winding_strand_mul (PureBraidGroup.mem_iff.1 β.2) (PureBraidGroup.mem_iff.1 γ.2) j
    have h := (map_zpow w ⟨_, PureBraidGroup.mem_iff.2 hb⟩ n).trans
      (congrArg (· ^ n) (winding_strand_sq j))
    rw [← ofAdd_zsmul, smul_eq_mul] at h
    rw [← hn]
    exact h
  exact ⟨n, hn, by simpa using key 0, by simpa using key 1⟩

/-- Ways stay the same if the ends turn as the crossings wind the strands around each other. -/
theorem mem_normalClosure_of_turns {β : BraidGroup 2} (hβ : BraidGroup.toPerm 2 β = 1)
    {j j' : Fin 2} {a a' b b' : FreeGroup (Fin 2)} {t t' : Multiplicative ℤ}
    (hb : winding b = winding a * t) (hb' : winding b' = winding a' * t')
    (h : winding (strand β j) * t' = winding (strand β j') * t) :
    (artinRepresentation 2 β (a⁻¹ * a'))⁻¹ * (strand β j * b⁻¹ * b' * (strand β j')⁻¹) ∈
      Subgroup.normalClosure {((List.finRange 2).map FreeGroup.of).prod} := by
  rw [mem_normalClosure_iff]
  have h := congrArg Multiplicative.toAdd h
  refine Multiplicative.toAdd.injective ?_
  simp only [map_mul, map_inv, winding_artinRepresentation hβ, hb, hb', toAdd_mul, toAdd_inv,
    toAdd_one] at h ⊢
  linarith

/-- The turns of the ends of two strands that stay joined by a wall: ways that differ by turns
around the ends compare their numbers with the crossings. -/
theorem turn_sub_turn {β : BraidGroup 2} {n : ℤ}
    (h₀ : winding (strand β 0) = Multiplicative.ofAdd (-n))
    (h₁ : winding (strand β 1) = Multiplicative.ofAdd n) (hβ : BraidGroup.toPerm 2 β = 1) {T : ℤ}
    {front : ℤ → ℤ} {a a' : ℤ → FreeGroup (Fin 2)}
    (ha : ∀ m, winding (a m) = Multiplicative.ofAdd (front (m % T) + m / T))
    (ha' : ∀ m, winding (a' m) = Multiplicative.ofAdd (front (m % T) + m / T)) {m m' r r' : ℤ}
    (hm : m % T = m' % T) (hr : (m + r) % T = (m' + r') % T)
    (h : (artinRepresentation 2 β ((a m)⁻¹ * a' m'))⁻¹ *
        (strand β 0 * (a (m + r))⁻¹ * a' (m' + r') * (strand β 1)⁻¹) ∈
      Subgroup.normalClosure {((List.finRange 2).map FreeGroup.of).prod}) :
    r' = r + 2 * n * T := by
  have e := mem_normalClosure_iff.1 h
  simp only [map_mul, map_inv, winding_artinRepresentation hβ, ha, ha', h₀, h₁, ← ofAdd_neg,
    ← ofAdd_add, ofAdd_eq_one, hm, hr] at e
  have h₂ := Int.emod_add_mul_ediv m T
  have h₃ := Int.emod_add_mul_ediv m' T
  have h₄ := Int.emod_add_mul_ediv (m + r) T
  have h₅ := Int.emod_add_mul_ediv (m' + r') T
  have h₆ : (m' + r') / T = (m + r) / T + 2 * n + m' / T - m / T := by linarith
  rw [h₆] at h₅
  linarith

end DefectTQFT.RTDefect

end
