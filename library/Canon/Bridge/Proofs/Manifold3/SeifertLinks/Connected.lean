import Canon.Lemmas.Manifold3.SeifertComplements

/-!
# Connected Seifert links and key-chain links

Of the links `S(p, q | X)` only those with `gcd(p, q) = 1` and `X = ∅` are connected, and of the
key-chain links only the one without keys.

## Main results

* `Knot.gcd_eq_one_and_eq_empty_of_isPreconnected_seifertLink`.
* `Knot.eq_zero_of_isPreconnected_keyChainLink`.
-/

noncomputable section

open Set Topology Metric
open Manifold3

namespace Knot

/-- A power with conjugates of a product exponent is an iterated power. -/
private theorem conjPow_mul_natCast (z : ℂ) (n : ℤ) (d : ℕ) :
    conjPow z (n * d) = conjPow z n ^ d := by
  rcases le_or_gt 0 n with h | h
  · rw [conjPow, conjPow, if_pos h, if_pos (by positivity), ← pow_mul,
      Int.toNat_mul h (by positivity), Int.toNat_natCast]
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [conjPow]
    · have h2 : n * (d : ℤ) < 0 := mul_neg_of_neg_of_pos h (by exact_mod_cast hd)
      rw [conjPow, conjPow, if_neg (not_le.2 h), if_neg (not_le.2 h2), ← pow_mul,
        ← neg_mul, Int.toNat_mul (by omega) (by positivity), Int.toNat_natCast]

/-- A power with conjugates of a real number is a power of it. -/
private theorem conjPow_ofReal (a : ℝ) (n : ℤ) : conjPow (a : ℂ) n = ((a ^ n.natAbs : ℝ) : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [conjPow]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [conjPow]
    · have h : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
      rw [conjPow, if_neg h, Complex.conj_ofReal]
      simp

/-- For a non-zero exponent the power with conjugates vanishes only at `0`. -/
private theorem conjPow_ne_zero {z : ℂ} (hz : z ≠ 0) (n : ℤ) : conjPow z n ≠ 0 := by
  rw [conjPow]
  split_ifs
  · exact pow_ne_zero _ hz
  · exact pow_ne_zero _ (by simpa using hz)

/-- A power with conjugates of `0` with non-zero exponent is `0`. -/
private theorem conjPow_zero {n : ℤ} (hn : n ≠ 0) : conjPow 0 n = 0 := by
  rw [conjPow]
  split_ifs with h
  · exact zero_pow (by omega)
  · rw [map_zero]
    exact zero_pow (by omega)

private theorem continuous_coords (i j : Fin 4) :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨x.1 i, x.1 j⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply_sphere i).prodMk (continuous_apply_sphere j))

/-- The two complex coordinates of a point of the sphere are not both zero. -/
private theorem coords_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h₁ : (⟨x.1 0, x.1 1⟩ : ℂ) = 0) : (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0 := fun h₂ => by
  obtain ⟨h0, h1⟩ := Complex.ext_iff.1 h₁
  obtain ⟨h2, h3⟩ := Complex.ext_iff.1 h₂
  simp only [Complex.zero_re, Complex.zero_im] at h0 h1 h2 h3
  have := sum_sq_apply_sphere x
  rw [h0, h1, h2, h3] at this
  norm_num at this

/-- Two positive numbers `a`, `b` with `a ^ |p| = b ^ |q|` on the unit circle. -/
private theorem exists_radii {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧ a ^ m = b ^ n := by
  have hcont : Continuous fun t : ℝ => t ^ m - √(1 - t ^ 2) ^ n := by fun_prop
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ by simp [hm, hn])
  have h' : a ^ m = √(1 - a ^ 2) ^ n := sub_eq_zero.1 h
  have ha0 : a ≠ 0 := fun h0 => by simp [h0, hm] at h'
  have ha1 : a ≠ 1 := fun h1 => by simp [h1, hn] at h'
  have ha' : 0 < 1 - a ^ 2 := by
    nlinarith [ha.1, lt_of_le_of_ne ha.2 ha1]
  exact ⟨a, √(1 - a ^ 2), lt_of_le_of_ne ha.1 (Ne.symm ha0), Real.sqrt_pos.2 ha',
    by rw [Real.sq_sqrt ha'.le]; ring, h'⟩

/-- A link `S(p, q | X)` that is connected has `gcd(p, q) = 1` and no marked circle. -/
theorem gcd_eq_one_and_eq_empty_of_isPreconnected_seifertLink {p q : ℤ} {X : Set (Fin 2)}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : IsPreconnected (seifertLink p q X)) :
    Int.gcd p q = 1 ∧ X = ∅ := by
  let S : Set (Fin 2) → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun X =>
    {x | conjPow ⟨x.1 0, x.1 1⟩ p = conjPow ⟨x.1 2, x.1 3⟩ q} ∪
      {x | 0 ∈ X ∧ x.1 2 = 0 ∧ x.1 3 = 0} ∪ {x | 1 ∈ X ∧ x.1 0 = 0 ∧ x.1 1 = 0}
  rw [seifertLink_eq_conjPow] at h
  change IsPreconnected (S X) at h
  set z₁ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x => ⟨x.1 0, x.1 1⟩
  set z₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x => ⟨x.1 2, x.1 3⟩
  have hne₂ : ∀ x, conjPow (z₁ x) p = conjPow (z₂ x) q → z₂ x ≠ 0 := fun x hx h2 => by
    rw [h2, conjPow_zero hq] at hx
    exact conjPow_ne_zero (fun h1 => coords_ne_zero x h1 h2) p hx
  obtain ⟨a, b, ha, hb, hab, hpow⟩ :=
    exists_radii (Int.natAbs_ne_zero.2 hp) (Int.natAbs_ne_zero.2 hq)
  let pt : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    sphereMk ((u : ℂ) * a).re ((u : ℂ) * a).im b 0 (by
      have : ((u : ℂ) * a).re ^ 2 + ((u : ℂ) * a).im ^ 2 = a ^ 2 := by
        rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_mul,
          Circle.normSq_coe, one_mul, Complex.normSq_ofReal]
        ring
      rw [this]
      linarith)
  have hpt₁ : ∀ u, z₁ (pt u) = (u : ℂ) * a := fun u => by
    apply Complex.ext <;> simp [z₁, pt, sphereMk]
  have hpt₂ : ∀ u, z₂ (pt u) = (b : ℂ) := fun u => by
    apply Complex.ext <;> simp [z₂, pt, sphereMk]
  have hptm : ∀ u : Circle, u ^ p = 1 → conjPow (z₁ (pt u)) p = conjPow (z₂ (pt u)) q := by
    intro u hu
    rw [hpt₁, hpt₂, conjPow_circle_mul, hu, Circle.coe_one, one_mul, conjPow_ofReal,
      conjPow_ofReal, hpow]
  have hpt0 : pt 1 ∈ S X :=
    Or.inl (Or.inl (hptm 1 (one_zpow p)))
  have hX : X = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ?_
    set A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      {x | conjPow (z₁ x) p = conjPow (z₂ x) q}
    set B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      {x | 0 ∈ X ∧ z₂ x = 0} ∪ {x | 1 ∈ X ∧ z₁ x = 0}
    have hsub : S X ⊆ A ∪ B := by
      rintro x ((hx | ⟨hX, h2, h3⟩) | ⟨hX, h0, h1⟩)
      · exact Or.inl hx
      · exact Or.inr (Or.inl ⟨hX, Complex.ext h2 h3⟩)
      · exact Or.inr (Or.inr ⟨hX, Complex.ext h0 h1⟩)
    have hA : IsClosed A := isClosed_eq (continuous_conjPow_apply (continuous_coords 0 1) p)
      (continuous_conjPow_apply (continuous_coords 2 3) q)
    have hB : IsClosed B := (isClosed_const.inter
      (isClosed_eq (continuous_coords 2 3) continuous_const)).union
      (isClosed_const.inter (isClosed_eq (continuous_coords 0 1) continuous_const))
    have hBne : (S X ∩ B).Nonempty := by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · refine ⟨sphereMk 1 0 0 0 (by norm_num), Or.inl (Or.inr ⟨hi, ?_, ?_⟩),
          Or.inl ⟨hi, Complex.ext ?_ ?_⟩⟩ <;> simp [z₂, sphereMk]
      · refine ⟨sphereMk 0 0 1 0 (by norm_num), Or.inr ⟨hi, ?_, ?_⟩,
          Or.inr ⟨hi, Complex.ext ?_ ?_⟩⟩ <;> simp [z₁, sphereMk]
    obtain ⟨x, -, hxA, hxB⟩ :=
      isPreconnected_closed_iff.1 h A B hA hB hsub ⟨pt 1, hpt0, hptm 1 (one_zpow p)⟩ hBne
    have hxA' : conjPow (z₁ x) p = conjPow (z₂ x) q := hxA
    rcases hxB with ⟨-, h2⟩ | ⟨-, h1⟩
    · exact hne₂ x hxA' h2
    · rw [h1, conjPow_zero hp] at hxA'
      exact conjPow_ne_zero (coords_ne_zero x h1) q hxA'.symm
  refine ⟨?_, hX⟩
  by_contra hd
  subst hX
  set d := Int.gcd p q
  have hd0 : 0 < d := Int.gcd_pos_of_ne_zero_left q hp
  obtain ⟨p', hp'⟩ : (d : ℤ) ∣ p := Int.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ : (d : ℤ) ∣ q := Int.gcd_dvd_right p q
  set F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    conjPow (z₁ x) p' / conjPow (z₂ x) q'
  have hmem : ∀ x ∈ S ∅, conjPow (z₁ x) p = conjPow (z₂ x) q := by
    rintro x ((hx | ⟨hX, -⟩) | ⟨hX, -⟩)
    · exact hx
    · exact hX.elim
    · exact hX.elim
  have hF : ContinuousOn F (S ∅) :=
    ((continuous_conjPow_apply (continuous_coords 0 1) p').continuousOn).div
      (continuous_conjPow_apply (continuous_coords 2 3) q').continuousOn
      fun x hx => conjPow_ne_zero (hne₂ x (hmem x hx)) q'
  have hroot : MapsTo F (S ∅) {w : ℂ | w ^ d = 1} := fun x hx => by
    show (conjPow (z₁ x) p' / conjPow (z₂ x) q') ^ d = 1
    rw [div_pow, ← conjPow_mul_natCast, ← conjPow_mul_natCast, mul_comm p', mul_comm q', ← hp',
      ← hq', hmem x hx, div_self (conjPow_ne_zero (hne₂ x (hmem x hx)) q)]
  have hfin : ({w : ℂ | w ^ d = 1}).Finite := by
    refine (Polynomial.nthRootsFinset d (1 : ℂ)).finite_toSet.subset fun w hw => ?_
    exact (Polynomial.mem_nthRootsFinset hd0 (1 : ℂ)).2 hw
  set u : Circle := Circle.exp (2 * Real.pi / (p : ℝ))
  have hpR : (p : ℝ) ≠ 0 := Int.cast_ne_zero.2 hp
  have hup : u ^ p = 1 := by
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hpR, Circle.exp_two_pi]
  have hu' : u ^ p' ≠ 1 := by
    rw [← Circle.exp_intCast_mul]
    intro h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
    have hcast : (p : ℝ) = (d : ℝ) * (p' : ℝ) := by exact_mod_cast hp'
    have hp'0 : (p' : ℝ) ≠ 0 := fun h0 => hpR (by rw [hcast, h0, mul_zero])
    have h2 : (1 : ℝ) = (m * d : ℤ) := by
      push_cast
      rw [hcast] at hm
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd0.ne'
      field_simp at hm
      linarith
    have h3 : m * (d : ℤ) = 1 := by exact_mod_cast h2.symm
    exact hd (by
      have := Int.eq_one_of_mul_eq_one_left (by positivity) h3
      exact_mod_cast this)
  have heq : F (pt u) = F (pt 1) :=
    IsPreconnected.constant_of_mapsTo h hfin.isDiscrete hF hroot
      (Or.inl (Or.inl (hptm u hup))) hpt0
  simp only [F, hpt₁, hpt₂, Circle.coe_one, one_mul, conjPow_circle_mul] at heq
  have hne : conjPow (a : ℂ) p' / conjPow (b : ℂ) q' ≠ 0 := div_ne_zero
    (conjPow_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') p')
    (conjPow_ne_zero (Complex.ofReal_ne_zero.2 hb.ne') q')
  rw [mul_div_assoc, mul_eq_right₀ hne] at heq
  exact hu' (Circle.coe_eq_one.1 heq)

/-- A key-chain link that is connected has no key. -/
theorem eq_zero_of_isPreconnected_keyChainLink {k : ℕ} (h : IsPreconnected (keyChainLink k)) :
    k = 0 := by
  by_contra hk
  obtain ⟨γ, hγ, hdis, hU⟩ := Knot.exists_circles_iUnion_range_eq k
  have hcl : ∀ i, IsClosed (range (γ i)) := fun i => (isCompact_range (hγ i).continuous).isClosed
  have hkl : keyChainLink k = ⋃ i, range (γ i) := hU.symm
  rw [hkl] at h
  set i₁ : Fin (k + 1) := Fin.succ ⟨0, Nat.pos_of_ne_zero hk⟩
  have hne : (0 : Fin (k + 1)) ≠ i₁ := (Fin.succ_ne_zero _).symm
  obtain ⟨x, -, hx0, hx1⟩ := isPreconnected_closed_iff.1 h (range (γ 0))
    (⋃ i ∈ ({i | i ≠ 0} : Set (Fin (k + 1))), range (γ i)) (hcl 0)
    ((toFinite _).isClosed_biUnion fun i _ => hcl i)
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rcases eq_or_ne i 0 with rfl | hi0
      · exact Or.inl hi
      · exact Or.inr (mem_biUnion hi0 hi))
    ⟨γ 0 1, mem_iUnion.2 ⟨0, 1, rfl⟩, 1, rfl⟩
    ⟨γ i₁ 1, mem_iUnion.2 ⟨i₁, 1, rfl⟩, mem_biUnion hne.symm ⟨1, rfl⟩⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx1
  exact disjoint_left.1 (hdis 0 i (Ne.symm hi)) hx0 hxi

end Knot

end
