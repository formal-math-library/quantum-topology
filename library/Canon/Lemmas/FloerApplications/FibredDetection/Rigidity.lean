/-
From rigidity of cocycles modulo two to rigidity of cocycles with values in finite two-groups and
in groups that are residually two-groups.
-/
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup

/-!
# Rigidity of cocycles

Let every point of a set `S` be joined in `S` to the set `A`, and suppose that a cocycle modulo
two on `S` which is trivial on the paths in `A` is trivial on all paths in `S` with ends in `A`.
Then two cocycles on `S` with values in a finite two-group, or in a group whose elements other
than one survive in finite two-groups, agree on the paths in `S` with ends in `A` as soon as they
agree on the paths in `A`.  The proof climbs a central series by steps of order two: the quotient
of two cocycles that agree modulo a central subgroup of order two is a cocycle modulo two.

## Main results

* `FarFloer.FibredDetection.eq_of_eqOn_of_isPGroup_two`,
  `FarFloer.FibredDetection.eq_of_eqOn_of_residually_two`
-/

open Set unitInterval VanKampen

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {S A : Set X}

/-- A two-group with more than one element has a central element of order two. -/
private theorem exists_central_involution {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hG : IsPGroup 2 G) : ∃ z : G, z ∈ Subgroup.center G ∧ z ≠ 1 ∧ z * z = 1 := by
  have := hG.center_nontrivial
  obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (1 : Subgroup.center G)
  have hx1 : x ≠ 1 := fun h => hne (Subtype.ext h)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hG x
  obtain rfl | ⟨k, rfl⟩ : k = 0 ∨ ∃ m, k = m + 1 := by
    rcases k with _ | m
    exacts [Or.inl rfl, Or.inr ⟨m, rfl⟩]
  · exact absurd (orderOf_eq_one_iff.1 (by simpa using hk)) hx1
  refine ⟨x ^ 2 ^ k, Subgroup.pow_mem _ hx _, fun h => ?_, ?_⟩
  · have := Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one h)
    rw [hk, pow_succ] at this
    have : 0 < 2 ^ k := by positivity
    omega
  · rw [← pow_add, ← two_mul, ← pow_succ', ← hk, pow_orderOf_eq_one]

/-- **Rigidity in finite two-groups.**  If cocycles modulo two on `S` that are trivial on the
paths in `A` are trivial on the paths in `S` with ends in `A`, then cocycles on `S` with values
in a finite two-group that agree on the paths in `A` agree on the paths in `S` with ends in
`A`. -/
theorem eq_of_eqOn_of_isPGroup_two (hAS : A ⊆ S)
    (hjoin : ∀ x ∈ S, ∃ a ∈ A, ∃ η : Path x a, ∀ t, η t ∈ S)
    (hrigid : ∀ d : ∀ a b : X, Path a b → Multiplicative (ZMod 2), IsCocycleOn S d →
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ A) → d _ _ p = 1) →
      ∀ {a b : X}, a ∈ A → b ∈ A → ∀ p : Path a b, (∀ t, p t ∈ S) → d _ _ p = 1)
    {G : Type} [Group G] [Finite G] (hG : IsPGroup 2 G) {Φ Ψ : ∀ a b : X, Path a b → G}
    (hΦ : IsCocycleOn S Φ) (hΨ : IsCocycleOn S Ψ)
    (he : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ A) → Φ _ _ p = Ψ _ _ p) {a b : X} (ha : a ∈ A)
    (hb : b ∈ A) (p : Path a b) (hp : ∀ t, p t ∈ S) : Φ _ _ p = Ψ _ _ p := by
  classical
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G a b with
  | _ n ih =>
  rcases subsingleton_or_nontrivial G with hs | hnt
  · exact Subsingleton.elim _ _
  obtain ⟨z, hzc, hz1, hzz⟩ := exists_central_involution hG
  let Z : Subgroup G := Subgroup.zpowers z
  have : Z.Normal := ⟨fun g hg h => by
    have hgc : g ∈ Subgroup.center G := (Subgroup.zpowers_le.2 hzc) hg
    rwa [Subgroup.mem_center_iff.1 hgc h, mul_inv_cancel_right]⟩
  have hcard : Nat.card (G ⧸ Z) < n := by
    have h2 : Nat.card Z = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by rwa [pow_two]) hz1
    have hpos : 0 < Nat.card (G ⧸ Z) := Nat.card_pos
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [h2, hn] at this
    omega
  let π : G →* G ⧸ Z := QuotientGroup.mk' Z
  -- the two cocycles agree modulo `z` on the paths with ends in `A`
  have hmod : ∀ {c d : X}, c ∈ A → d ∈ A → ∀ q : Path c d, (∀ t, q t ∈ S) →
      π (Φ _ _ q) = π (Ψ _ _ q) := by
    intro c d hc hd q hq
    refine ih _ hcard (hG.to_quotient Z) (Φ := fun a b p => π (Φ a b p))
      (Ψ := fun a b p => π (Ψ a b p)) ⟨fun p q hp hq => ?_, fun p q hp hq h => ?_⟩
      ⟨fun p q hp hq => ?_, fun p q hp hq h => ?_⟩ (fun p hp => congrArg π (he p hp)) hc hd q hq rfl
    · simp only [hΦ.1 p q hp hq, map_mul]
    · exact congrArg π (hΦ.2 p q hp hq h)
    · simp only [hΨ.1 p q hp hq, map_mul]
    · exact congrArg π (hΨ.2 p q hp hq h)
  -- gauge both to the ends in `A`
  have hend : ∀ x ∈ S, ∃ c ∈ A, ∃ η : Path x c, (∀ t, η t ∈ S) ∧
      (x ∈ A → Φ _ _ η = 1 ∧ Ψ _ _ η = 1) := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact ⟨x, hxA, Path.refl x, fun _ => hx, fun _ => ⟨hΦ.refl hx, hΨ.refl hx⟩⟩
    · obtain ⟨c, hc, η, hη⟩ := hjoin x hx
      exact ⟨c, hc, η, hη, fun h => absurd h hxA⟩
  choose c hc η hη hη1 using hend
  let u : X → G := fun x => if hx : x ∈ S then Φ _ _ (η x hx) else 1
  let v : X → G := fun x => if hx : x ∈ S then Ψ _ _ (η x hx) else 1
  have hΦ' := hΦ.gauge u
  have hΨ' := hΨ.gauge v
  -- their quotient lies in the subgroup of order two
  let D : ∀ a b : X, Path a b → G := fun a b p =>
    ((u a)⁻¹ * Φ a b p * u b)⁻¹ * ((v a)⁻¹ * Ψ a b p * v b)
  have hD : ∀ {x y : X} (q : Path x y), (∀ t, q t ∈ S) → D _ _ q ∈ Z := by
    intro x y q hq
    have hx : x ∈ S := by simpa using hq 0
    have hy : y ∈ S := by simpa using hq 1
    have hw := Path.trans_mem (Path.symm_mem (hη x hx)) (Path.trans_mem hq (hη y hy))
    have hval : ∀ {Θ : ∀ a b : X, Path a b → G}, IsCocycleOn S Θ →
        Θ _ _ ((η x hx).symm.trans (q.trans (η y hy))) =
          (Θ _ _ (η x hx))⁻¹ * Θ _ _ q * Θ _ _ (η y hy) := by
      intro Θ hΘ
      rw [hΘ.1 _ _ (Path.symm_mem (hη x hx)) (Path.trans_mem hq (hη y hy)),
        hΘ.1 _ _ hq (hη y hy), mul_assoc, hΘ.symm _ (hη x hx)]
    have h := hmod (hc x hx) (hc y hy) _ hw
    rw [hval hΦ, hval hΨ] at h
    simp only [D, u, v, dif_pos hx, dif_pos hy]
    exact (QuotientGroup.eq).1 h
  have hZ : ∀ g ∈ Z, g = 1 ∨ g = z := by
    intro g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    have h2 : z ^ (2 : ℤ) = 1 := by rw [zpow_two, hzz]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact Or.inl (by rw [zpow_mul, h2, one_zpow])
    · exact Or.inr (by rw [zpow_add, zpow_mul, h2, one_zpow, zpow_one, one_mul])
  let f : G → Multiplicative (ZMod 2) := fun g => if g = 1 then 1 else Multiplicative.ofAdd 1
  have hd : IsCocycleOn S fun a b p => f (D a b p) := by
    refine ⟨fun {x y w} q r hq hr => ?_, fun q r hq hr h => ?_⟩
    · have hcent : ∀ g, g * D _ _ q = D _ _ q * g := fun g =>
        Subgroup.mem_center_iff.1 ((Subgroup.zpowers_le.2 hzc) (hD q hq)) g
      have hmul : D _ _ (q.trans r) = D _ _ q * D _ _ r := by
        have h1 := hΦ'.1 q r hq hr
        have h2 := hΨ'.1 q r hq hr
        beta_reduce at h1 h2
        show _⁻¹ * _ = _
        rw [h1, h2, mul_inv_rev]
        set Q := (u x)⁻¹ * Φ _ _ q * u y
        set R := (u y)⁻¹ * Φ _ _ r * u w
        set Q' := (v x)⁻¹ * Ψ _ _ q * v y
        set R' := (v y)⁻¹ * Ψ _ _ r * v w
        calc R⁻¹ * Q⁻¹ * (Q' * R') = R⁻¹ * D _ _ q * R' := by
              simp only [D, Q, Q', mul_assoc]
          _ = D _ _ q * (R⁻¹ * R') := by rw [hcent, mul_assoc]
          _ = D _ _ q * D _ _ r := rfl
      show f (D _ _ (q.trans r)) = f (D _ _ q) * f (D _ _ r)
      rw [hmul]
      rcases hZ _ (hD q hq) with e | e <;> rcases hZ _ (hD r hr) with e' | e' <;>
        simp [f, e, e', hzz, hz1]
      decide
    · show f (D _ _ q) = f (D _ _ r)
      simp only [D, hΦ.2 q r hq hr h, hΨ.2 q r hq hr h]
  have hDA : ∀ {x y : X} (q : Path x y), x ∈ A → y ∈ A → D _ _ q = (Φ _ _ q)⁻¹ * Ψ _ _ q := by
    intro x y q hx hy
    simp [D, u, v, dif_pos (hAS hx), dif_pos (hAS hy), (hη1 x (hAS hx) hx).1,
      (hη1 x (hAS hx) hx).2, (hη1 y (hAS hy) hy).1, (hη1 y (hAS hy) hy).2]
  have hzero := hrigid _ hd (fun {x y} q hq => by
    show f (D _ _ q) = 1
    rw [hDA q (by simpa using hq 0) (by simpa using hq 1), he q hq, inv_mul_cancel]
    exact if_pos rfl) ha hb p hp
  have hzero' : f (D _ _ p) = 1 := hzero
  rcases hZ _ (hD p hp) with e | e
  · rw [hDA p ha hb] at e
    exact inv_mul_eq_one.1 e
  · rw [e] at hzero'
    exact absurd hzero' (by simp only [f, hz1, if_false]; decide)

/-- **Rigidity in groups that are residually two-groups.** -/
theorem eq_of_eqOn_of_residually_two (hAS : A ⊆ S)
    (hjoin : ∀ x ∈ S, ∃ a ∈ A, ∃ η : Path x a, ∀ t, η t ∈ S)
    (hrigid : ∀ d : ∀ a b : X, Path a b → Multiplicative (ZMod 2), IsCocycleOn S d →
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ A) → d _ _ p = 1) →
      ∀ {a b : X}, a ∈ A → b ∈ A → ∀ p : Path a b, (∀ t, p t ∈ S) → d _ _ p = 1)
    {G : Type*} [Group G]
    (hG : ∀ g : G, g ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (θ : G →* P),
      IsPGroup 2 P ∧ θ g ≠ 1)
    {Φ Ψ : ∀ a b : X, Path a b → G} (hΦ : IsCocycleOn S Φ) (hΨ : IsCocycleOn S Ψ)
    (he : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ A) → Φ _ _ p = Ψ _ _ p) {a b : X} (ha : a ∈ A)
    (hb : b ∈ A) (p : Path a b) (hp : ∀ t, p t ∈ S) : Φ _ _ p = Ψ _ _ p := by
  by_contra hne
  obtain ⟨P, _, _, θ, hP, hθ⟩ := hG ((Φ _ _ p)⁻¹ * Ψ _ _ p) (mt inv_mul_eq_one.1 hne)
  have h := eq_of_eqOn_of_isPGroup_two hAS hjoin hrigid hP (Φ := fun a b q => θ (Φ a b q))
    (Ψ := fun a b q => θ (Ψ a b q))
    ⟨fun q r hq hr => by simp only [hΦ.1 q r hq hr, map_mul],
      fun q r hq hr h => congrArg θ (hΦ.2 q r hq hr h)⟩
    ⟨fun q r hq hr => by simp only [hΨ.1 q r hq hr, map_mul],
      fun q r hq hr h => congrArg θ (hΨ.2 q r hq hr h)⟩
    (fun q hq => congrArg θ (he q hq)) ha hb p hp
  exact hθ (by rw [map_mul, map_inv, inv_mul_eq_one]; exact h)

end FarFloer.FibredDetection
