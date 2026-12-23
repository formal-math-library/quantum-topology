import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Families
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.PathOrder
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SameType
import Canon.Bridge.Proofs.Knot.TwoBridgeType
import Canon.Lemmas.Knot.SliceRibbon.Lisca.BaseFractions

/-!
# Ribbon knots of the three base fractions

A symmetric union of six strands whose pieces make one path is a ribbon knot, and for three
families of braids it is a plat of four strands.  The parities of the parameters make one path,
and the types of the plats are the three base fractions of ribbon pairs.  So a two-bridge knot of
a ribbon pair is ribbon.

## Main results

* `Canon.TwoBridgeRibbon.exists_isRibbonKnot_baseFraction`
* `Knot.SliceRibbon.Lisca.isRibbonKnot_of_isRibbonPair`
-/

noncomputable section

open scoped Manifold

namespace Canon

open BraidGroup

namespace Link

/-- The second parameter of a type may be replaced by its inverse modulo the first. -/
theorem IsTwoBridgeOfType.of_dvd_mul_sub_one {p : ℕ} {m m' : ℤ} {L : Link}
    (h : L.IsTwoBridgeOfType p m) (hd : (p : ℤ) ∣ m' * m - 1) : L.IsTwoBridgeOfType p m' := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, hl, ?_⟩
  obtain ⟨a, ha⟩ := hd
  simp only [IsSchubertPair] at hs ⊢
  rcases hs with ⟨h2, ⟨b, hb⟩ | ⟨b, hb⟩⟩ | ⟨h2, ⟨b, hb⟩ | ⟨b, hb⟩⟩
  · exact .inl ⟨h2, .inr ⟨a - m' * b, by linear_combination ha - m' * hb⟩⟩
  · exact .inl ⟨h2, .inl ⟨(continuedFractionPair l).1 * a - m' * b,
      by linear_combination (continuedFractionPair l).1 * ha - m' * hb⟩⟩
  · exact .inr ⟨h2, .inr ⟨m' * b - a, by linear_combination m' * hb - ha⟩⟩
  · exact .inr ⟨h2, .inl ⟨m' * b - (continuedFractionPair l).1 * a,
      by linear_combination m' * hb - (continuedFractionPair l).1 * ha⟩⟩

end Link

namespace BridgePlat

/-- The conjugates of the inverse middle crossing act by the transvections along the images of two
nested minima. -/
theorem platAction_conj_middle (b : BraidGroup 4) (v : ℤ × ℤ) :
    platAction (b * (σ 1)⁻¹ * b⁻¹) v =
      v + (v.1 * (platAction b (platBase true)).2 - v.2 * (platAction b (platBase true)).1) •
        platAction b (platBase true) := by
  have e : ∀ g b : BraidGroup 4,
      g * b * (σ 1)⁻¹ * (g * b)⁻¹ = g * (b * (σ 1)⁻¹ * b⁻¹) * g⁻¹ := fun g b => by group
  induction b using BraidGroup.induction_on generalizing v with
  | one => ext <;> simp [platBase, Equiv.Perm.inv_def, add_comm]
  | σ_mul i b ih =>
    rw [e]
    simp only [map_mul platAction (σ i), map_mul platAction (σ i * _), map_inv platAction (σ i),
      Equiv.Perm.mul_apply, ih]
    generalize platAction b (platBase true) = u
    fin_cases i <;> ext <;>
      simp [Equiv.Perm.inv_def, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring
  | inv_σ_mul i b ih =>
    rw [e]
    simp only [map_mul platAction (σ i)⁻¹, map_mul platAction ((σ i)⁻¹ * _), inv_inv,
      map_inv platAction (σ i), Equiv.Perm.mul_apply, ih]
    generalize platAction b (platBase true) = u
    fin_cases i <;> ext <;>
      simp [Equiv.Perm.inv_def, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

/-- Every coprime pair is the image of two nested minima. -/
theorem exists_platAction_eq {y w : ℤ} (h : IsCoprime y w) :
    ∃ b, platAction b (platBase true) = (y, w) := by
  induction hN : w.natAbs using Nat.strong_induction_on generalizing y w with
  | h N ih =>
    rcases eq_or_ne w 0 with rfl | hw
    · rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with rfl | rfl
      · exact ⟨σ 1 * σ 0, by simp [platBase]⟩
      · exact ⟨(σ 1)⁻¹ * (σ 0)⁻¹, by simp [platBase, Equiv.Perm.inv_def]⟩
    · have hc : IsCoprime (-w) (y % w) := by
        have := (h.add_mul_left_left (-(y / w))).symm.neg_left
        rwa [mul_neg, ← sub_eq_add_neg, ← Int.emod_def] at this
      obtain ⟨b, hb⟩ := ih (y % w).natAbs (by
        have h1 := Int.emod_nonneg y hw
        have h2 := Int.emod_lt_abs y hw
        rw [Int.abs_eq_natAbs] at h2
        omega) hc rfl
      refine ⟨σ 0 ^ (y / w) * (σ 0 * σ 1 * σ 0) * b, ?_⟩
      have := Int.mul_ediv_add_emod y w
      simp [hb, Prod.ext_iff]
      linarith

end BridgePlat

namespace TwoBridgeRibbon

open SlicedTangle BridgePlat

/-- A permutation of the first four of six places. -/
def lowerPerm : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 6) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom (Fin 4) (Fin 2)).comp (MonoidHom.inl _ _))

/-- The permutation of a braid of the first four strands. -/
theorem toPerm_lowerFour (b : BraidGroup 4) : toPerm (lowerFour b) = lowerPerm (toPerm b) := by
  have h : (toPerm.comp lowerFour : BraidGroup 4 →* Equiv.Perm (Fin 6)) = lowerPerm.comp toPerm :=
    hom_ext fun i => by
      simp only [MonoidHom.comp_apply, lowerFour, shift_σ, toPerm_σ]
      revert i
      decide
  exact DFunLike.congr_fun h b

/-- The permutation of a power of a crossing depends on the parity of the exponent. -/
theorem toPerm_σ_zpow {n : ℕ} (i : Fin (n - 1)) (k : ℤ) :
    toPerm (σ i ^ k) = if Even k then 1 else Equiv.swap (left i) (right i) := by
  rw [map_zpow, toPerm_σ, zpow_eq_zpow_emod' k (n := 2) (by rw [pow_two, Equiv.swap_mul_self]),
    Nat.cast_ofNat]
  rcases Int.even_or_odd k with h | h
  · rw [if_pos h, show k % 2 = 0 from Int.even_iff.1 h, zpow_zero]
  · rw [if_neg (Int.not_even_iff_odd.2 h), show k % 2 = 1 from Int.odd_iff.1 h, zpow_one]

/-- A braid of four strands that carries two nested minima to a pair with odd second entry gives
one path. -/
theorem isConnecting_lowerFour {b : BraidGroup 4} {y w : ℤ}
    (hb : platAction b (platBase true) = (y, w)) (hw : Odd w) :
    IsConnecting (toPerm (lowerFour b * windowShift))⁻¹ := by
  have key : ∀ π : Equiv.Perm (Fin 4), (nestedClass π).2 = true → IsConnecting (lowerPerm π *
      (Equiv.swap (4 : Fin 6) 5 * Equiv.swap 3 4 * Equiv.swap 2 3 * Equiv.swap 1 2))⁻¹ := by
    decide +kernel
  rw [map_mul, toPerm_lowerFour]
  have hc := key (toPerm b) ((odd_platAction_iff b).2.1 (by rwa [hb]))
  simpa [windowShift, left, right] using hc

/-- The second family gives one path when `n + e` is even. -/
theorem isConnecting_family₂ {n e : ℤ} (h : Even (n + e)) :
    IsConnecting (toPerm ((σ 1)⁻¹ * σ 0 ^ n * σ 1 * σ 3 * σ 2 ^ e * windowShift))⁻¹ := by
  simp only [windowShift, map_mul, map_inv, toPerm_σ, toPerm_σ_zpow]
  rw [Int.even_add] at h
  by_cases hn : Even n <;> simp only [hn, h.symm] <;> decide +kernel

/-- The third family gives one path when `c` is even. -/
theorem isConnecting_family₃ {c : ℤ} (hc : Even c) (k : ℤ) :
    IsConnecting (toPerm (σ 1 ^ c * σ 0 ^ (k + 1) * σ 1 * (σ 3)⁻¹ * σ 2 ^ k * windowShift))⁻¹ := by
  simp only [windowShift, map_mul, map_inv, toPerm_σ, toPerm_σ_zpow, Int.even_add_one, hc, if_true]
  by_cases hk : Even k <;> simp only [hk, not_true, not_false_eq_true, if_true, if_false] <;>
    decide +kernel

/-- A plat of four strands with the image `(± m², n)`, where `n` is `- q` or `- q⁻¹` modulo `m²`,
is of the type `q` or `- q`. -/
theorem isTwoBridgeOfType_or_of_isPlatOf {K : Knot} {β : BraidGroup 4} {d n m q : ℤ}
    (hK : IsPlatOf K β false) (hv : platAction β (platBase false) = (d, n))
    (hd : d.natAbs = (m ^ 2).natAbs) (hn : m ^ 2 ∣ n + q ∨ m ^ 2 ∣ n * q + 1) :
    K.1.IsTwoBridgeOfType (m ^ 2).natAbs q ∨ K.1.IsTwoBridgeOfType (m ^ 2).natAbs (-q) := by
  obtain ⟨n', hn', ht⟩ := exists_isTwoBridgeOfType_of_isPlatOf hK hv
  rw [hd] at ht
  have hp : ∀ {x : ℤ}, m ^ 2 ∣ x → ((m ^ 2).natAbs : ℤ) ∣ x := fun h => Int.natAbs_dvd.2 h
  rcases hn' with rfl | rfl
  · rcases hn with h | h
    · exact .inr (ht.of_dvd_sub (hp (by rw [show -q - n' = -(n' + q) by ring]; exact h.neg_right)))
    · exact .inr (ht.of_dvd_mul_sub_one
        (hp (by rw [show -q * n' - 1 = -(n' * q + 1) by ring]; exact h.neg_right)))
  · rcases hn with h | h
    · exact .inl (ht.of_dvd_sub (hp (by rwa [show q - -n = n + q by ring])))
    · exact .inl (ht.of_dvd_mul_sub_one
        (hp (by rw [show q * -n - 1 = -(n * q + 1) by ring]; exact h.neg_right)))

/-- **The base fractions.** For each of the three base fractions there is a ribbon knot of its
type, up to mirror image. -/
theorem exists_isRibbonKnot_baseFraction {m q : ℤ} (hm : Odd m)
    (h : (∃ k, IsCoprime m k ∧ q = m * k + 1) ∨
      (∃ n e : ℤ, 2 * m + 1 = (2 * n + 1) * (2 * e - 1) ∧ q = (2 * n + 1) * (m - 1)) ∨
      ∃ n e : ℤ, Odd n ∧ m = (n + 1) * (2 * e - 1) - 1 ∧ q = (2 * e - 1) * (m + 1)) :
    ∃ K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      _root_.Knot.IsRibbonKnot K.toSphere ∧
        (K.toPeriodOneKnot.1.IsTwoBridgeOfType (m ^ 2).natAbs q ∨
          K.toPeriodOneKnot.1.IsTwoBridgeOfType (m ^ 2).natAbs (-q)) := by
  rcases h with ⟨k, hk, rfl⟩ | ⟨n, e, hP, rfl⟩ | ⟨n, e, hn, rfl, rfl⟩
  · obtain ⟨b, hb⟩ := exists_platAction_eq hk.symm
    obtain ⟨K, hR, hK⟩ := exists_isRibbonKnot_of_isConnecting (lowerFour b)
      (isConnecting_lowerFour hb hm) false true
    refine ⟨K, hR, isTwoBridgeOfType_or_of_isPlatOf (d := m ^ 2) (n := m ^ 2 - (m * k + 1))
      (isPlatOf_family₁ b false hK) ?_ rfl (.inl ⟨1, by ring⟩)⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, cond_false,
      platAction_conj_middle, hb]
    ext <;> simp [platBase] <;> ring
  · have hne : Even (n + e) := by
      have e1 : m = 2 * (n * e) - (n - e) - 1 := by linarith
      rcases Int.even_or_odd' (n + e) with ⟨j, hj | hj⟩
      · exact ⟨j, by omega⟩
      · rw [e1, Int.odd_iff] at hm
        omega
    obtain ⟨K, hR, hK⟩ :=
      exists_isRibbonKnot_of_isConnecting _ (isConnecting_family₂ hne) true false
    refine ⟨K, hR, isTwoBridgeOfType_or_of_isPlatOf (d := -m ^ 2)
      (n := -(2 * e - 1) * (m - 1)) (isPlatOf_family₂ n e hK) ?_ (Int.natAbs_neg _)
      (.inr ⟨3 - 2 * m, by linear_combination (m - 1) ^ 2 * hP⟩)⟩
    obtain rfl : m = 2 * (n * e) - (n - e) - 1 := by linarith
    ext <;> simp [platBase, map_zpow, -zpow_neg, -zpow_ofNat, Equiv.Perm.inv_def] <;> ring
  · obtain ⟨K, hR, hK⟩ := exists_isRibbonKnot_of_isConnecting _
      (isConnecting_family₃ hn.add_one (e - 1)) true false
    refine ⟨K, hR, isTwoBridgeOfType_or_of_isPlatOf
      (d := -((n + 1) * (2 * e - 1) - 1) ^ 2)
      (n := -((2 * e - 1) * ((n + 1) * (2 * e - 1) - 1 + 1)) - ((n + 1) * (2 * e - 1) - 1) ^ 2)
      (isPlatOf_family₃ (n + 1) (e - 1) hK) ?_ (Int.natAbs_neg _) (.inl ⟨-1, by ring⟩)⟩
    ext <;> simp [platBase, map_zpow, -zpow_neg, -zpow_ofNat, Equiv.Perm.inv_def] <;> ring

end TwoBridgeRibbon

end Canon

namespace Knot.SliceRibbon.Lisca

/-- **Ribbon pairs give ribbon knots.** A two-bridge knot of a ribbon pair, or of its mirror
type, is ribbon. -/
theorem isRibbonKnot_of_isRibbonPair {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p q : ℕ}
    (hp : 1 < p) (ho : Odd p) (h : IsRibbonPair p q)
    (hL : L.toPeriodOneKnot.1.IsTwoBridgeOfType p q ∨
      L.toPeriodOneKnot.1.IsTwoBridgeOfType p (-q)) : IsRibbonKnot L.toSphere := by
  obtain ⟨m, q₀, hpm, hm, hq₀, hc⟩ := h.exists_baseFraction ho
  obtain ⟨K, hR, hK⟩ := Canon.TwoBridgeRibbon.exists_isRibbonKnot_baseFraction hm hq₀
  rw [show (m ^ 2).natAbs = p by rw [← hpm, Int.natAbs_natCast]] at hK
  obtain ⟨a, ha, hKa⟩ : ∃ a, (a = q₀ ∨ a = -q₀) ∧ K.toPeriodOneKnot.1.IsTwoBridgeOfType p a :=
    hK.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  obtain ⟨c, hc', hLc⟩ : ∃ c : ℤ, (c = q ∨ c = -q) ∧ L.toPeriodOneKnot.1.IsTwoBridgeOfType p c :=
    hL.elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  refine hR.of_isTwoBridgeOfType hp hKa hLc ?_
  have hn : ∀ {x y : ℤ}, (p : ℤ) ∣ x → -x = y → (p : ℤ) ∣ y := fun hx hy => hy ▸ hx.neg_right
  have swap : ∀ x y : ℤ,
      ((p : ℤ) ∣ x - y ∨ (p : ℤ) ∣ x + y ∨ (p : ℤ) ∣ x * y - 1 ∨ (p : ℤ) ∣ x * y + 1) →
      ((p : ℤ) ∣ x - -y ∨ (p : ℤ) ∣ x + -y ∨ (p : ℤ) ∣ x * -y - 1 ∨ (p : ℤ) ∣ x * -y + 1) ∧
        ((p : ℤ) ∣ -x - y ∨ (p : ℤ) ∣ -x + y ∨ (p : ℤ) ∣ -x * y - 1 ∨ (p : ℤ) ∣ -x * y + 1) := by
    rintro x y (h | h | h | h)
    · exact ⟨.inr (.inl (by rwa [← sub_eq_add_neg])), .inr (.inl (hn h (by ring)))⟩
    · exact ⟨.inl (by rwa [sub_neg_eq_add]), .inl (hn h (by ring))⟩
    · exact ⟨.inr (.inr (.inr (hn h (by ring)))), .inr (.inr (.inr (hn h (by ring))))⟩
    · exact ⟨.inr (.inr (.inl (hn h (by ring)))), .inr (.inr (.inl (hn h (by ring))))⟩
  rcases ha with rfl | rfl <;> rcases hc' with rfl | rfl
  exacts [hc, (swap _ _ hc).2, (swap _ _ hc).1, (swap _ _ (swap _ _ hc).2).1]

end Knot.SliceRibbon.Lisca

end
