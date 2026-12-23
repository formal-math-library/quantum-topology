/-
Exactness of an endomorphism which commutes with a free action of a finite 2-group.
-/
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Free actions of 2-groups and exactness

Let a finite 2-group act freely on a set `X`, and let `d` be an endomorphism of the vector space
over the field with two elements with the basis `X` which commutes with the action.  If the
endomorphism of the space of the orbits is exact, then `d` is exact.

## Main results

* `FurtherProofs.FreeTwoGroup.ker_le_range_of_isPGroup_two`
-/

open Finsupp

universe w

namespace FurtherProofs.FreeTwoGroup

/-- Exactness passes to the source of a map `Q` whose kernel is that of `1 + T`. -/
theorem ker_le_range_of_involution {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {d T : V →ₗ[ZMod 2] V} {Q : V →ₗ[ZMod 2] W}
    {e : W →ₗ[ZMod 2] W} (hQ : Function.Surjective Q) (hT : ∀ v, Q v = 0 ↔ v = T v)
    (hT' : ∀ v, Q v = 0 → ∃ w, v = w + T w) (hd : ∀ v, d (T v) = T (d v))
    (hdd : ∀ v, d (d (d (d v))) = d (d v)) (he : ∀ v, e (Q v) = Q (d v)) (h : e.ker ≤ e.range) :
    d.ker ≤ d.range := by
  have hex : ∀ v, Q (d v) = 0 → ∃ u, Q v = Q (d u) := fun v hv => by
    obtain ⟨w, hw⟩ := h (show Q v ∈ e.ker by rw [LinearMap.mem_ker, he, hv])
    obtain ⟨u, rfl⟩ := hQ w
    exact ⟨u, hw.symm.trans (he u)⟩
  intro v hv
  have hv0 : d v = 0 := hv
  obtain ⟨u, hu⟩ := hex v (by rw [hv0, map_zero])
  have h1 : Q (v - d (u - d (d u))) = 0 := by
    rw [map_sub, map_sub, map_sub, ← he (d (d u)), ← he (d u), ← hu, he, he, hv0, map_zero,
      map_zero, sub_zero, hu, sub_self]
  obtain ⟨w, hw⟩ := hT' _ h1
  have h2 : Q (d w) = 0 := by
    have h3 := congrArg d hw
    rw [map_sub, map_sub, map_sub, hv0, hdd, sub_self, sub_zero, map_add, hd] at h3
    rw [hT]
    exact (eq_neg_of_add_eq_zero_left h3.symm).trans (ZModModule.neg_eq_self _)
  obtain ⟨s, hs⟩ := hex w h2
  have h4 := (hT (w - d s)).1 (by rw [map_sub, hs, sub_self])
  refine ⟨u - d (d u) + (s + T s), ?_⟩
  have h5 : w + T w = d s + T (d s) := by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub] at h4
    rwa [← ZModModule.sub_eq_add, ← ZModModule.sub_eq_add]
  rw [map_add, map_add d s, hd, ← h5, ← hw, add_sub_cancel]

variable {X Y : Type*}

section Involution

variable {τ : X → X} {p : X → Y} (hτ : ∀ x, τ (τ x) = x) (hne : ∀ x, τ x ≠ x)
  (hp : ∀ x x', p x = p x' ↔ x' = x ∨ x' = τ x)

include hτ hne hp

/-- The sums over the orbits of an involution. -/
theorem mapDomain_apply_of_involution (v : X →₀ ZMod 2) (x : X) :
    v.mapDomain p (p x) = v x + v (τ x) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [mapDomain_add, add_apply, hv, hw, add_apply, add_apply]; abel
  | single a b =>
    rw [mapDomain_single, single_apply, single_apply, single_apply]
    by_cases h1 : a = x
    · rw [if_pos (congrArg p h1), if_pos h1, if_neg (h1 ▸ (hne a).symm), add_zero]
    by_cases h2 : a = τ x
    · rw [if_pos ((hp a x).2 (.inr (by rw [h2, hτ]))), if_neg h1, if_pos h2, zero_add]
    · rw [if_neg fun h => ((hp a x).1 h).elim (h1 ∘ Eq.symm) fun h => h2 (by rw [h, hτ]), if_neg h1,
        if_neg h2, add_zero]

omit hne hp in
theorem mapDomain_involution_apply (v : X →₀ ZMod 2) (x : X) : v.mapDomain τ x = v (τ x) := by
  have h := mapDomain_apply (Function.LeftInverse.injective hτ) v (τ x)
  rwa [hτ] at h

/-- The sums over the orbits vanish for invariant functions only. -/
theorem mapDomain_eq_zero_iff_of_involution (hs : Function.Surjective p) (v : X →₀ ZMod 2) :
    v.mapDomain p = 0 ↔ v = v.mapDomain τ := by
  rw [Finsupp.ext_iff, Finsupp.ext_iff, hs.forall]
  refine forall_congr' fun x => ?_
  rw [mapDomain_apply_of_involution hτ hne hp, mapDomain_involution_apply hτ, zero_apply,
    ← ZModModule.sub_eq_add, sub_eq_zero]

/-- An invariant function is the sum of a function and its image. -/
theorem exists_eq_add_of_involution (hs : Function.Surjective p) (v : X →₀ ZMod 2)
    (hv : v.mapDomain p = 0) : ∃ w, v = w + w.mapDomain τ := by
  classical
  refine ⟨v.filter fun x => Function.surjInv hs (p x) = x, Finsupp.ext fun x => ?_⟩
  rw [add_apply, mapDomain_involution_apply hτ, filter_apply, filter_apply,
    ← (hp x (τ x)).2 (.inr rfl)]
  rcases (hp x _).1 (Function.surjInv_eq hs (p x)).symm with h | h
  · rw [if_pos h, if_neg (fun h' => hne x (h'.symm.trans h)), add_zero]
  · rw [if_neg (fun h' => hne x (h.symm.trans h')), if_pos h, zero_add,
      ← mapDomain_involution_apply hτ,
      ← (mapDomain_eq_zero_iff_of_involution hτ hne hp hs v).1 hv]

end Involution

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

/-- Exactness passes to the orbits of a subgroup of index two. -/
theorem exists_exact_of_index_eq_two (hfree : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1) {p : X → Y}
    (hp : Function.Surjective p) (hpΓ : ∀ x x', p x = p x' ↔ ∃ γ : Γ, γ • x = x')
    {d : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2} {e : (Y →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2}
    (hd : ∀ (γ : Γ) v, d (v.mapDomain (γ • ·)) = (d v).mapDomain (γ • ·))
    (hdd : ∀ v, d (d (d (d v))) = d (d v)) (he : ∀ v, e (v.mapDomain p) = (d v).mapDomain p)
    (h : e.ker ≤ e.range) {N : Subgroup Γ} (hN : N.index = 2) :
    ∃ e' : (MulAction.orbitRel.Quotient N X →₀ ZMod 2) →ₗ[ZMod 2]
        MulAction.orbitRel.Quotient N X →₀ ZMod 2,
      (∀ v, e' (v.mapDomain (Quotient.mk _)) = (d v).mapDomain (Quotient.mk _)) ∧
        e'.ker ≤ e'.range := by
  have hmk : ∀ {x x' : X}, (Quotient.mk _ x : MulAction.orbitRel.Quotient N X) = Quotient.mk _ x' ↔
      ∃ n ∈ N, n • x' = x := fun {x x'} => by
    rw [Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun ⟨n, hn⟩ => ⟨n, n.2, hn⟩, fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩⟩
  have := Subgroup.normal_of_index_eq_two hN
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra! hg
    rw [(Subgroup.eq_top_iff' N).2 hg, Subgroup.index_top] at hN
    exact absurd hN (by decide)
  let q : X → MulAction.orbitRel.Quotient N X := Quotient.mk _
  have hq : Function.Surjective q := Quotient.mk_surjective
  have hqn : ∀ n ∈ N, (q ∘ (n • ·) : X → _) = q := fun n hn => funext fun x => hmk.2 ⟨n, hn, rfl⟩
  let τ : MulAction.orbitRel.Quotient N X → MulAction.orbitRel.Quotient N X :=
    Quotient.lift (fun x => q (g • x)) fun x x' hx => by
      obtain ⟨n, hn, rfl⟩ := hmk.1 (Quotient.sound hx)
      exact hmk.2 ⟨g * n * g⁻¹, this.conj_mem n hn g, by simp [mul_smul]⟩
  let p' : MulAction.orbitRel.Quotient N X → Y := Quotient.lift p fun x x' hx => by
    obtain ⟨n, -, rfl⟩ := hmk.1 (Quotient.sound hx)
    exact ((hpΓ _ _).2 ⟨n, rfl⟩).symm
  let e' : (MulAction.orbitRel.Quotient N X →₀ ZMod 2) →ₗ[ZMod 2]
      MulAction.orbitRel.Quotient N X →₀ ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) (Quotient.lift (fun x => (d (single x 1)).mapDomain q)
      fun x x' hx => by
        obtain ⟨n, hn, rfl⟩ := hmk.1 (Quotient.sound hx)
        have h1 : single (n • x') (1 : ZMod 2) = (single x' 1).mapDomain (n • ·) := by
          rw [mapDomain_single]
        simp only [h1, hd, ← mapDomain_comp, hqn n hn])
  have he' : ∀ v, e' (v.mapDomain q) = (d v).mapDomain q := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [mapDomain_add, map_add, map_add, mapDomain_add, hv, hw]
    | single a b =>
      rw [mapDomain_single, linearCombination_single, ← smul_single_one a b, map_smul,
        mapDomain_smul]
      rfl
  have hqv : Function.Surjective (mapDomain q : (X →₀ ZMod 2) → _) := mapDomain_surjective hq
  have hτ : ∀ y, τ (τ y) = y := hq.forall.2 fun x =>
    hmk.2 ⟨g * g, Subgroup.mul_self_mem_of_index_two hN g, mul_smul g g x⟩
  have hne : ∀ y, τ y ≠ y := hq.forall.2 fun x hx => by
    obtain ⟨n, hn, hx⟩ := hmk.1 hx
    have h1 := hfree (n⁻¹ * g) x (by rw [mul_smul, ← hx, inv_smul_smul])
    exact hg (inv_mul_eq_one.1 h1 ▸ hn)
  have hp' : ∀ y y', p' y = p' y' ↔ y' = y ∨ y' = τ y := hq.forall₂.2 fun x x' => by
    refine (hpΓ x x').trans ⟨?_, ?_⟩
    · rintro ⟨γ, rfl⟩
      by_cases hγ : γ ∈ N
      · exact .inl (hmk.2 ⟨γ, hγ, rfl⟩)
      · refine .inr (hmk.2 ⟨γ * g⁻¹, ?_, by rw [smul_smul, inv_mul_cancel_right]⟩)
        rw [Subgroup.mul_mem_iff_of_index_two hN, inv_mem_iff]
        exact iff_of_false hγ hg
    · rintro (h1 | h1)
      · obtain ⟨n, -, hn⟩ := hmk.1 h1
        exact ⟨n, hn⟩
      · obtain ⟨n, -, hn⟩ := hmk.1 h1
        exact ⟨n * g, by rw [mul_smul, hn]⟩
  have hps : Function.Surjective p' := fun y => (hp y).imp' q fun x hx => hx
  refine ⟨e', he', ker_le_range_of_involution (T := lmapDomain _ (ZMod 2) τ)
    (Q := lmapDomain _ (ZMod 2) p') (e := e) (mapDomain_surjective hps)
    (mapDomain_eq_zero_iff_of_involution hτ hne hp' hps)
    (exists_eq_add_of_involution hτ hne hp' hps) (hqv.forall.2 fun v => ?_)
    (hqv.forall.2 fun v => ?_) (hqv.forall.2 fun v => ?_) h⟩
  · have h1 : ∀ w : X →₀ ZMod 2, (w.mapDomain q).mapDomain τ = (w.mapDomain (g • ·)).mapDomain q :=
      fun w => by rw [← mapDomain_comp, ← mapDomain_comp]; rfl
    change e' ((v.mapDomain q).mapDomain τ) = (e' (v.mapDomain q)).mapDomain τ
    rw [h1, he', hd, he', h1]
  · rw [he', he', he', he', hdd]
  · have h1 : ∀ w : X →₀ ZMod 2, (w.mapDomain q).mapDomain p' = w.mapDomain p :=
      fun w => by rw [← mapDomain_comp]; rfl
    change e ((v.mapDomain q).mapDomain p') = (e' (v.mapDomain q)).mapDomain p'
    rw [h1, he, he', h1]

/-- Exactness for a trivial group. -/
theorem ker_le_range_of_injective {p : X → Y} (hp : Function.Bijective p)
    {d : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2} {e : (Y →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2}
    (he : ∀ v, e (v.mapDomain p) = (d v).mapDomain p) (h : e.ker ≤ e.range) : d.ker ≤ d.range := by
  intro v hv
  obtain ⟨w, hw⟩ := h (show v.mapDomain p ∈ e.ker by
    rw [LinearMap.mem_ker, he, LinearMap.mem_ker.1 hv, mapDomain_zero])
  obtain ⟨u, rfl⟩ := mapDomain_surjective hp.2 w
  exact ⟨u, mapDomain_injective hp.1 ((he u).symm.trans hw)⟩

/-- A group of order `2 ^ (n + 1)` has a subgroup of index two. -/
theorem exists_subgroup_index_eq_two {n : ℕ} (hn : Nat.card Γ = 2 ^ (n + 1)) :
    ∃ N : Subgroup Γ, Nat.card N = 2 ^ n ∧ N.index = 2 := by
  have : Finite Γ := Nat.finite_of_card_ne_zero (hn ▸ by positivity)
  obtain ⟨N, hN⟩ := Sylow.exists_subgroup_card_pow_prime (G := Γ) 2
    (hn ▸ pow_dvd_pow 2 n.le_succ)
  refine ⟨N, hN, ?_⟩
  have h := N.card_mul_index
  rw [hN, hn, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

/-- Exactness upstairs for the space of the orbits of a group of given order. -/
private theorem ker_le_range_aux {d : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2}
    (hdd : ∀ v, d (d (d (d v))) = d (d v)) (n : ℕ) :
    ∀ (Γ : Type w) [Group Γ] [MulAction Γ X], Nat.card Γ = 2 ^ n →
      (∀ (γ : Γ) (x : X), γ • x = x → γ = 1) →
      (∀ (γ : Γ) v, d (v.mapDomain (γ • ·)) = (d v).mapDomain (γ • ·)) →
      (∃ e : (MulAction.orbitRel.Quotient Γ X →₀ ZMod 2) →ₗ[ZMod 2]
          MulAction.orbitRel.Quotient Γ X →₀ ZMod 2,
        (∀ v, e (v.mapDomain (Quotient.mk _)) = (d v).mapDomain (Quotient.mk _)) ∧
          e.ker ≤ e.range) → d.ker ≤ d.range := by
  induction n with
  | zero =>
    intro Γ _ _ hn hfree hd ⟨e, he, h⟩
    have := (Nat.card_eq_one_iff_unique.1 hn).1
    refine ker_le_range_of_injective ⟨fun x x' hx => ?_, Quotient.mk_surjective⟩ he h
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hx)
    exact hγ.symm.trans (by rw [Subsingleton.elim γ 1]; exact one_smul Γ x')
  | succ n ih =>
    intro Γ _ _ hn hfree hd ⟨e, he, h⟩
    obtain ⟨N, hN, hN2⟩ := exists_subgroup_index_eq_two hn
    refine ih N hN (fun γ x hx => Subtype.ext (hfree γ x hx)) (fun γ => hd γ)
      (exists_exact_of_index_eq_two hfree Quotient.mk_surjective (fun x x' => ?_) hd hdd he h hN2)
    rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply]
    rfl

/-- If the square of `d` is diagonal, it is idempotent. -/
theorem sq_apply_sq_of_single {d : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2}
    (hdd : ∀ x, ∃ c : ZMod 2, d (d (single x 1)) = single x c) (v : X →₀ ZMod 2) :
    d (d (d (d v))) = d (d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single a b =>
    obtain ⟨c, hc⟩ := hdd a
    rw [← smul_single_one a c] at hc
    have hcc : ∀ c : ZMod 2, c * c = c := by decide
    rw [← smul_single_one a b]
    simp only [map_smul, hc, smul_smul, mul_assoc, hcc]

/-- **Exactness upstairs.**  If a finite 2-group acts freely on `X` with orbits `Y`, and `e` is the
endomorphism of the orbits induced by `d`, then `d` is exact if `e` is. -/
theorem ker_le_range_of_isPGroup_two [Finite Γ] (hΓ : IsPGroup 2 Γ)
    (hfree : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1) {p : X → Y} (hp : Function.Surjective p)
    (hpΓ : ∀ x x', p x = p x' ↔ ∃ γ : Γ, γ • x = x')
    {d : (X →₀ ZMod 2) →ₗ[ZMod 2] X →₀ ZMod 2} {e : (Y →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2}
    (hd : ∀ (γ : Γ) v, d (v.mapDomain (γ • ·)) = (d v).mapDomain (γ • ·))
    (hdd : ∀ x, ∃ c : ZMod 2, d (d (single x 1)) = single x c)
    (he : ∀ v, e (v.mapDomain p) = (d v).mapDomain p) (h : e.ker ≤ e.range) :
    d.ker ≤ d.range := by
  obtain ⟨n, hn⟩ := hΓ.exists_card_eq
  have hdd' := sq_apply_sq_of_single hdd
  rcases n with - | n
  · have := (Nat.card_eq_one_iff_unique.1 hn).1
    refine ker_le_range_of_injective ⟨fun x x' hx => ?_, hp⟩ he h
    obtain ⟨γ, rfl⟩ := (hpΓ x x').1 hx
    rw [Subsingleton.elim γ 1, one_smul]
  · obtain ⟨N, hN, hN2⟩ := exists_subgroup_index_eq_two hn
    exact ker_le_range_aux hdd' n N hN (fun γ x hx => Subtype.ext (hfree γ x hx)) (fun γ => hd γ)
      (exists_exact_of_index_eq_two hfree hp hpΓ hd hdd' he h hN2)

end FurtherProofs.FreeTwoGroup
