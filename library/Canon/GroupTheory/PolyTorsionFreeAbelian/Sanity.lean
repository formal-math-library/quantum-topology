/-
Tests for poly-torsion-free-abelian groups.
-/
import Canon.GroupTheory.PolyTorsionFreeAbelian
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Tests for PTFA groups

A torsion-free abelian group is PTFA, and so is an extension of one by a PTFA group, thus the
non-abelian group `ℤ ⋊ ℤ` of the Klein bottle; a PTFA group has no element of finite order and is
solvable; the group of order two is not PTFA.

The notion is that of the source: there is then also a series of subgroups normal in the whole
group, the rational derived series.  A subgroup of a PTFA group is PTFA.
-/

namespace Group.PolyTorsionFreeAbelianSanity

/-- A torsion-free abelian group is PTFA. -/
theorem isPTFA_of_commGroup (G : Type*) [CommGroup G]
    (h : ∀ (x : G) (n : ℕ), 0 < n → x ^ n = 1 → x = 1) : IsPolyTorsionFreeAbelian G := by
  refine ⟨1, fun i => if i = 0 then ⊤ else ⊥, by simp, by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  refine ⟨by simp, fun x _ y _ => by simp, fun x _ n hn hx => ?_⟩
  simp at hx ⊢
  exact h x n hn hx

/-- The infinite cyclic group is PTFA. -/
theorem isPTFA_int : IsPolyTorsionFreeAbelian (Multiplicative ℤ) :=
  isPTFA_of_commGroup _ fun x n hn hx => by
    have h : (n : ℤ) * x.toAdd = 0 := by
      have := congrArg Multiplicative.toAdd hx
      simpa using this
    rcases mul_eq_zero.1 h with h | h
    · omega
    · exact Multiplicative.toAdd.injective (by simpa using h)

/-- The trivial group is PTFA. -/
theorem isPTFA_punit : IsPolyTorsionFreeAbelian PUnit :=
  ⟨0, fun _ => ⊥, Subsingleton.elim _ _, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- In a PTFA group only the identity has finite order. -/
theorem eq_one_of_pow_eq_one {G : Type*} [Group G] (hG : IsPolyTorsionFreeAbelian G) (x : G)
    (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  obtain ⟨m, H, h0, hm, h⟩ := hG
  have key : ∀ i ≤ m, x ∈ H i := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact Subgroup.mem_top x
    | succ i ih =>
      intro hi
      exact (h i (by omega)).2.2 x (ih (by omega)) n hn (by rw [hx]; exact one_mem _)
  have := key m le_rfl
  rw [hm] at this
  simpa using this

/-- A PTFA group is solvable, its derived series reaching the identity. -/
theorem exists_derivedSeries_eq_bot {G : Type*} [Group G] (hG : IsPolyTorsionFreeAbelian G) :
    ∃ m, derivedSeries G m = ⊥ := by
  obtain ⟨m, H, h0, hm, h⟩ := hG
  refine ⟨m, le_bot_iff.1 ?_⟩
  rw [← hm]
  have key : ∀ i ≤ m, derivedSeries G i ≤ H i := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      rw [derivedSeries_succ, Subgroup.commutator_le]
      intro a ha b hb
      exact (h i (by omega)).2.1 a (ih (by omega) ha) b (ih (by omega) hb)
  exact key m le_rfl

/-- An extension of a torsion-free abelian group by a PTFA group is PTFA. -/
theorem isPTFA_of_ker {G Q : Type*} [Group G] [CommGroup Q] (f : G →* Q)
    (hQ : ∀ (x : Q) (n : ℕ), 0 < n → x ^ n = 1 → x = 1) (hN : IsPolyTorsionFreeAbelian f.ker) :
    IsPolyTorsionFreeAbelian G := by
  obtain ⟨m, H, h0, hm, h⟩ := hN
  have hK : (H 0).map f.ker.subtype = f.ker := by
    rw [h0, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine ⟨m + 1, fun i => if i = 0 then ⊤ else (H (i - 1)).map f.ker.subtype, by simp,
    by simp [hm], fun i hi => ?_⟩
  rcases i with _ | i
  · refine ⟨by simp, fun x _ y _ => ?_, fun x _ n hn hx => ?_⟩
    · simp [hK, mul_comm (f x) (f y)]
    · simp only [zero_add, one_ne_zero, if_false, Nat.sub_self, hK, MonoidHom.mem_ker,
        map_pow] at hx ⊢
      exact hQ _ n hn hx
  · obtain ⟨hle, hc, ht⟩ := h i (by omega)
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    refine ⟨Subgroup.map_mono hle, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨_, hc a ha b hb, by simp⟩
    · rintro _ ⟨a, ha, rfl⟩ n hn ⟨b, hb, hab⟩
      obtain rfl : b = a ^ n := Subgroup.subtype_injective _ (hab.trans (map_pow _ a n).symm)
      exact ⟨a, ht a ha n hn hb, rfl⟩

/-- The group `ℤ ⋊ ℤ` of the Klein bottle is PTFA and not abelian. -/
theorem exists_isPTFA_nonabelian :
    ∃ (G : Type) (_ : Group G), IsPolyTorsionFreeAbelian G ∧ ∃ x y : G, x * y ≠ y * x := by
  let φ : Multiplicative ℤ →* MulAut (Multiplicative ℤ) := zpowersHom _ (MulEquiv.inv _)
  have hz : ∀ (x : Multiplicative ℤ) (n : ℕ), 0 < n → x ^ n = 1 → x = 1 := fun x n hn hx =>
    eq_one_of_pow_eq_one isPTFA_int x n hn hx
  refine ⟨Multiplicative ℤ ⋊[φ] Multiplicative ℤ, inferInstance, isPTFA_of_ker
    (SemidirectProduct.rightHom (φ := φ)) hz ?_, SemidirectProduct.inl (Multiplicative.ofAdd 1),
    SemidirectProduct.inr (Multiplicative.ofAdd 1), fun h => ?_⟩
  · rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
    let e := MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := φ))
    let _ : CommGroup (SemidirectProduct.inl (φ := φ)).range :=
      { (inferInstance : Group (SemidirectProduct.inl (φ := φ)).range) with
        mul_comm := fun x y => e.symm.injective (by rw [map_mul, map_mul, mul_comm]) }
    refine isPTFA_of_commGroup _ fun x n hn hx => e.symm.injective ?_
    exact (hz _ n hn (by rw [← map_pow, hx, map_one])).trans (map_one _).symm
  · have h1 := congrArg (fun g => g.left.toAdd) h
    simp [φ, zpowersHom_apply] at h1

/-- A step of a series below `A`: `A / K` is abelian without torsion. -/
def IsStep {G : Type*} [Group G] (A K : Subgroup G) : Prop :=
  K ≤ A ∧ (∀ x ∈ A, ∀ y ∈ A, x * y * x⁻¹ * y⁻¹ ∈ K) ∧
    ∀ x ∈ A, ∀ n : ℕ, 0 < n → x ^ n ∈ K → x ∈ K

/-- The rational derived series: each term is the least step below the one before it. -/
def rationalSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | i + 1 => sInf {K | IsStep (rationalSeries G i) K}

/-- The least step is a step, and it is normal in the whole group if the term before it is. -/
theorem isStep_rationalSeries (G : Type*) [Group G] (i : ℕ) :
    IsStep (rationalSeries G i) (rationalSeries G (i + 1)) ∧ (rationalSeries G i).Normal := by
  have step : ∀ i, IsStep (rationalSeries G i) (rationalSeries G (i + 1)) := fun i => by
    simp only [rationalSeries]
    refine ⟨sInf_le ⟨le_rfl, fun x hx y hy => mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx))
      (inv_mem hy), fun x hx _ _ _ => hx⟩, ?_, ?_⟩
    · exact fun x hx y hy => Subgroup.mem_sInf.2 fun K hK => hK.2.1 x hx y hy
    · exact fun x hx n hn h => Subgroup.mem_sInf.2 fun K hK =>
        hK.2.2 x hx n hn (Subgroup.mem_sInf.1 h K hK)
  refine ⟨step i, ?_⟩
  induction i with
  | zero => exact inferInstanceAs (⊤ : Subgroup G).Normal
  | succ i ih =>
    refine ⟨fun x hx g => Subgroup.mem_sInf.2 fun K hK => ?_⟩
    let c : G →* G := (MulAut.conj g).toMonoidHom
    have hc : ∀ y, c y ∈ rationalSeries G i ↔ y ∈ rationalSeries G i := fun y =>
      ⟨fun h => by simpa [c, mul_assoc] using ih.conj_mem _ h g⁻¹, fun h => ih.conj_mem y h g⟩
    have hK' : IsStep (rationalSeries G i) (K.comap c) := by
      refine ⟨fun y hy => (hc y).1 (hK.1 hy), fun a ha b hb => ?_, fun a ha n hn h => ?_⟩
      · simpa only [Subgroup.mem_comap, map_mul, map_inv] using
          hK.2.1 _ ((hc a).2 ha) _ ((hc b).2 hb)
      · exact hK.2.2 _ ((hc a).2 ha) n hn (by simpa only [Subgroup.mem_comap, map_pow] using h)
    exact Subgroup.mem_sInf.1 hx _ hK'

/-- **The source's definition**: a group is PTFA exactly when an ascending series from the trivial
group to the whole one, of subgroups normal in the whole group, has torsion-free abelian
factors. -/
theorem isPTFA_iff_exists_normal_series (G : Type*) [Group G] :
    IsPolyTorsionFreeAbelian G ↔ ∃ (n : ℕ) (N : ℕ → Subgroup G),
      N 0 = ⊥ ∧ N n = ⊤ ∧ (∀ i, (N i).Normal) ∧ ∀ i < n, N i ≤ N (i + 1) ∧
        ⁅N (i + 1), N (i + 1)⁆ ≤ N i ∧
          ∀ x ∈ N (i + 1), ∀ k : ℕ, 0 < k → x ^ k ∈ N i → x ∈ N i := by
  constructor
  · rintro ⟨m, H, h0, hm, h⟩
    have below : ∀ i ≤ m, rationalSeries G i ≤ H i := by
      intro i
      induction i with
      | zero => intro; simp [h0]
      | succ i ih =>
        intro hi
        obtain ⟨hle, hc, ht⟩ := h i (by omega)
        have hS := (isStep_rationalSeries G i).1
        refine le_trans (sInf_le (a := rationalSeries G (i + 1) ⊓ H (i + 1)) ?_) inf_le_right
        refine ⟨inf_le_left.trans hS.1, fun x hx y hy => ?_, fun x hx k hk hp => ?_⟩
        · exact ⟨hS.2.1 x hx y hy, hc x (ih (by omega) hx) y (ih (by omega) hy)⟩
        · exact ⟨hS.2.2 x hx k hk hp.1, ht x (ih (by omega) hx) k hk hp.2⟩
    refine ⟨m, fun i => rationalSeries G (m - i), ?_, by simp [rationalSeries],
      fun i => (isStep_rationalSeries G _).2, fun i hi => ?_⟩
    · simpa [hm] using below m le_rfl
    · have e : m - i = m - (i + 1) + 1 := by omega
      simp only [e]
      obtain ⟨⟨hle, hc, ht⟩, -⟩ := isStep_rationalSeries G (m - (i + 1))
      exact ⟨hle, Subgroup.commutator_le.2 fun a ha b hb => hc a ha b hb, ht⟩
  · rintro ⟨n, N, h0, hn, -, h⟩
    refine ⟨n, fun i => N (n - i), by simp [hn], by simp [h0], fun i hi => ?_⟩
    have e : n - i = n - (i + 1) + 1 := by omega
    obtain ⟨hle, hc, ht⟩ := h (n - (i + 1)) (by omega)
    simp only [e]
    exact ⟨hle, fun a ha b hb => hc (Subgroup.commutator_mem_commutator ha hb), ht⟩

/-- A subgroup of a PTFA group is PTFA. -/
theorem isPTFA_subgroup {G : Type*} [Group G] (hG : IsPolyTorsionFreeAbelian G) (A : Subgroup G) :
    IsPolyTorsionFreeAbelian A := by
  obtain ⟨m, H, h0, hm, h⟩ := hG
  refine ⟨m, fun i => (H i).comap A.subtype, by simp [h0], ?_, fun i hi => ?_⟩
  · simp [hm, MonoidHom.comap_bot]
  · obtain ⟨hle, hc, ht⟩ := h i hi
    exact ⟨Subgroup.comap_mono hle, fun a ha b hb => hc _ ha _ hb,
      fun a ha k hk hp => ht _ ha k hk (by simpa only [Subgroup.mem_comap, map_pow] using hp)⟩

/-- The group of order two is not PTFA. -/
theorem not_isPTFA_zmod_two : ¬ IsPolyTorsionFreeAbelian (Multiplicative (ZMod 2)) := fun h =>
  absurd (eq_one_of_pow_eq_one h (Multiplicative.ofAdd 1) 2 two_pos (by decide)) (by decide)

end Group.PolyTorsionFreeAbelianSanity
