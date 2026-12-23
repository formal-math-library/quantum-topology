import Canon.Lemmas.ClassicalLanglands.LineModule.Basic
import Canon.Lemmas.RingTheory.LengthAtPrime.Component
import Canon.Lemmas.RingTheory.LengthAtPrime.OpenSet

/-!
# Lengths of the cohomology along the projective line

Let `ξ` be a symbol on the projective line which has finitely many zeros over a point on the support
of a sheaf. The lengths of the cohomology in degrees `-1` and `0` differ there, unless all the zeros
are components of the support.

## Main results

* `Module.lengthAt_total_le`: lengths of the cohomology of a total complex.
* `LineSheaf.FormMap.mem_minimalPrimes`: zeros over a point where the lengths agree.
-/

noncomputable section

namespace Module

variable {S : Type*} [CommRing S] (θ : Ideal S) [θ.IsPrime]

/-- The lengths at a prime of the cohomology of the total complex of a square. -/
theorem lengthAt_total_le {A B M : Type*} [AddCommGroup A] [Module S A] [AddCommGroup B]
    [Module S B] [AddCommGroup M] [Module S M] (E : M ≃ₗ[S] A × B) {X : End S A} {Y : End S B}
    {δ δ' : A →ₗ[S] B} {d : A →ₗ[S] M} {e : M →ₗ[S] B} (hX : ∀ a, δ' (X a) = Y (δ a))
    (hd : ∀ a, E (d a) = (X a, δ a)) (he : ∀ m, e m = δ' (E m).1 - Y (E m).2) :
    lengthAt θ (LinearMap.ker d) + lengthAt θ (A ⧸ LinearMap.range X) +
        lengthAt θ (LinearMap.ker Y) ≤
      lengthAt θ (LinearMap.ker X) + lengthAt θ (d.Homology e) +
        lengthAt θ (B ⧸ LinearMap.range Y) := by
  let α : LinearMap.ker X →ₗ[S] LinearMap.ker Y := δ.restrict fun a ha => by
    rw [LinearMap.mem_ker, ← hX, LinearMap.mem_ker.1 ha, map_zero]
  let κ : LinearMap.ker Y →ₗ[S] d.Homology e := Submodule.mkQ _ ∘ₗ
    (E.symm.toLinearMap ∘ₗ LinearMap.inr S A B).restrict fun b hb => by
      simpa [he] using hb
  let β : d.Homology e →ₗ[S] A ⧸ LinearMap.range X := Submodule.liftQ _
    ((LinearMap.range X).mkQ ∘ₗ LinearMap.fst S A B ∘ₗ E.toLinearMap ∘ₗ
      (LinearMap.ker e).subtype) (by
    rintro ⟨_, hm⟩ ⟨a, rfl⟩
    simp [hd])
  let γ : A ⧸ LinearMap.range X →ₗ[S] B ⧸ LinearMap.range Y := Submodule.mapQ _ _ δ' (by
    rintro _ ⟨a, rfl⟩
    exact ⟨δ a, (hX a).symm⟩)
  have hκ : ∀ b, κ b = Submodule.Quotient.mk ⟨E.symm (0, b), by simp [he]⟩ := fun _ => rfl
  have hβ : ∀ m, β (Submodule.Quotient.mk m) = Submodule.Quotient.mk (E m).1 := fun _ => rfl
  have hk : ∀ a, d a = 0 → X a = 0 ∧ δ a = 0 := fun a ha => by
    have := hd a
    rwa [ha, map_zero, eq_comm, Prod.mk_eq_zero] at this
  have h1 : lengthAt θ (LinearMap.ker d) ≤ lengthAt θ (LinearMap.ker α) :=
    lengthAt_le_of_injective θ
      { toFun := fun a => ⟨⟨a, (hk a a.2).1⟩, Subtype.ext (hk a a.2).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } fun a b h =>
          Subtype.ext (congrArg (fun z : LinearMap.ker α => (z.1 : A)) h)
  have h2 : LinearMap.ker κ = LinearMap.range α := by
    ext b
    rw [LinearMap.mem_ker, hκ, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      have h : (X a, δ a) = (0, (b : B)) := by rw [← hd, ha]; exact E.apply_symm_apply _
      exact ⟨⟨a, congrArg Prod.fst h⟩, Subtype.ext (congrArg Prod.snd h)⟩
    · rintro ⟨a, rfl⟩
      refine ⟨a, E.injective ?_⟩
      rw [hd, LinearMap.mem_ker.1 a.2]
      exact (E.apply_symm_apply _).symm
  have h3 : LinearMap.ker β = LinearMap.range κ := by
    ext m
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, hβ, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      have hm := he m
      rw [m.2, ← ha, hX, ← map_sub, eq_comm, ← LinearMap.mem_ker] at hm
      refine ⟨-⟨_, hm⟩, (Submodule.Quotient.eq _).2 ⟨-a, E.injective ?_⟩⟩
      rw [hd, Submodule.subtype_apply, Submodule.coe_sub, map_sub]
      refine Prod.ext ?_ ?_
      · simp [ha]
      · simp
    · rintro ⟨b, hb⟩
      rw [hκ, Submodule.Quotient.eq] at hb
      obtain ⟨a, ha⟩ := hb
      have h := hd a
      rw [ha, Submodule.subtype_apply, Submodule.coe_sub, map_sub] at h
      exact ⟨-a, by simpa [neg_eq_iff_eq_neg] using (congrArg Prod.fst h).symm⟩
  have h4 : LinearMap.ker γ = LinearMap.range β := by
    ext a
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨Submodule.Quotient.mk ⟨E.symm (a, b), by simp [he, hb]⟩, by simp [hβ]⟩
    · rintro ⟨m, hm⟩
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
      rw [Submodule.mkQ_apply, hβ, Submodule.Quotient.eq] at hm
      obtain ⟨a', ha'⟩ := hm
      refine ⟨(E m).2 - δ a', ?_⟩
      rw [map_sub, ← hX, ha', map_sub, ← sub_eq_zero.1 ((he m).symm.trans m.2)]
      abel
  have h5 := lengthAt_le_of_injective θ _ (LinearMap.range γ).subtype_injective
  rw [lengthAt_eq_ker_add_range θ α, lengthAt_eq_ker_add_range θ κ, lengthAt_eq_ker_add_range θ β,
    lengthAt_eq_ker_add_range θ γ, h2, h3, h4]
  calc _ ≤ lengthAt θ (LinearMap.ker α) + (lengthAt θ (LinearMap.range β) +
        lengthAt θ (B ⧸ LinearMap.range Y)) +
          (lengthAt θ (LinearMap.range α) + lengthAt θ (LinearMap.range κ)) := by gcongr
    _ = _ := by ring

end Module

open Polynomial Module

namespace LineSheaf.FormMap

variable {S N₀ N₁ N : Type*} [CommRing S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] {L : LineSheaf S N₀ N₁ N}
  (ξ : L.FormMap) (θ : Ideal S) [θ.IsPrime]

private theorem eq_zero_of_add_le {h k₀ k₁ k q₀ q₁ q : ℕ∞} (hh : h ≠ ⊤) (hk₀ : k₀ ≠ ⊤)
    (hk₁ : k₁ ≠ ⊤) (hk : k ≠ ⊤) (hq₀ : q₀ ≠ ⊤) (hq₁ : q₁ ≠ ⊤)
    (hle : h + (k₀ + q₀ + (k₁ + q₁)) + k ≤ k₀ + k₁ + h + (k + q)) (h₀ : q ≤ q₀) (h₁ : q ≤ q₁) :
    q₀ = 0 ∧ q₁ = 0 := by
  have hq := ne_top_of_le_ne_top hq₀ h₀
  lift h to ℕ using hh
  lift k₀ to ℕ using hk₀
  lift k₁ to ℕ using hk₁
  lift k to ℕ using hk
  lift q₀ to ℕ using hq₀
  lift q₁ to ℕ using hq₁
  lift q to ℕ using hq
  norm_cast at *
  omega

/-- The lengths at a prime of the cohomology over the line and over its charts. -/
theorem lengthAt_le :
    lengthAt θ (LinearMap.ker ξ.d) + (lengthAt θ (N₀ ⧸ LinearMap.range ξ.op₀) +
        lengthAt θ (N₁ ⧸ LinearMap.range ξ.op₁)) + lengthAt θ (LinearMap.ker ξ.op) ≤
      lengthAt θ (LinearMap.ker ξ.op₀) + lengthAt θ (LinearMap.ker ξ.op₁) +
        lengthAt θ (ξ.d.Homology ξ.e) + lengthAt θ (N ⧸ LinearMap.range ξ.op) := by
  have h := lengthAt_total_le θ (LinearEquiv.prodAssoc S N₀ N₁ N).symm
    (X := ξ.op₀.prodMap ξ.op₁) (Y := ξ.op) (δ := L.res₀.coprod (-L.res₁))
    (δ' := L.res₀.coprod (L.coord.symm.toLinearMap ∘ₗ L.coord.symm.toLinearMap ∘ₗ L.res₁))
    (d := ξ.d) (e := ξ.e) (fun a => by simp [ξ.res₀_op₀, ξ.res₁_op₁])
    (fun _ => Prod.ext rfl (sub_eq_add_neg _ _))
    fun m => (ξ.e_apply m).trans (add_sub_assoc _ _ _).symm
  have h1 : lengthAt θ (LinearMap.ker (ξ.op₀.prodMap ξ.op₁)) ≤
      lengthAt θ (LinearMap.ker ξ.op₀) + lengthAt θ (LinearMap.ker ξ.op₁) := by
    rw [← lengthAt_prod]
    exact lengthAt_le_of_injective θ
      { toFun := fun a => (⟨a.1.1, congrArg Prod.fst a.2⟩, ⟨a.1.2, congrArg Prod.snd a.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun a b h => Subtype.ext (Prod.ext (congrArg (fun z => (z.1 : N₀)) h)
        (congrArg (fun z => (z.2 : N₁)) h))
  have h2 : lengthAt θ (N₀ ⧸ LinearMap.range ξ.op₀) + lengthAt θ (N₁ ⧸ LinearMap.range ξ.op₁) ≤
      lengthAt θ ((N₀ × N₁) ⧸ LinearMap.range (ξ.op₀.prodMap ξ.op₁)) := by
    rw [← lengthAt_prod]
    refine lengthAt_le_of_surjective θ (Submodule.liftQ _
      ((LinearMap.range ξ.op₀).mkQ.prodMap (LinearMap.range ξ.op₁).mkQ) ?_) ?_
    · rintro _ ⟨a, rfl⟩
      simp
    · rintro ⟨a, b⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
      exact ⟨Submodule.Quotient.mk (a, b), rfl⟩
  calc _ ≤ _ := by gcongr
    _ ≤ _ := h
    _ ≤ _ := by gcongr

theorem lengthAt_ker_d_le : lengthAt θ (LinearMap.ker ξ.d) ≤
    lengthAt θ (LinearMap.ker ξ.op₀) + lengthAt θ (LinearMap.ker ξ.op₁) := by
  rw [← lengthAt_prod]
  exact lengthAt_le_of_injective θ
    { toFun := fun a => (⟨a.1.1, congrArg Prod.fst a.2⟩,
        ⟨a.1.2, congrArg (fun z : N₀ × N₁ × N => z.2.1) a.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun a b h => Subtype.ext (Prod.ext (congrArg (fun z => (z.1 : N₀)) h)
      (congrArg (fun z => (z.2 : N₁)) h))

variable [IsNoetherianRing S] (hξ : ∀ y, ξ.op (L.coord y) = L.coord (ξ.op y))
  {T₀ T₁ : Type*} [CommRing T₀] [Algebra S T₀] [Module T₀ N₀] [IsScalarTower S T₀ N₀]
  [CommRing T₁] [Algebra S T₁] [Module T₁ N₁] [IsScalarTower S T₁ N₁]
  [Module.Finite T₀ N₀] [Module.Finite T₁ N₁] {t₀ x₀ : T₀} {t₁ x₁ : T₁}
  (h₀ : Algebra.adjoin S {t₀, x₀} = ⊤) (ht₀ : ∀ y, L.coord₀ y = t₀ • y)
  (hx₀ : ∀ y, ξ.op₀ y = x₀ • y)
  (h₁ : Algebra.adjoin S {t₁, x₁} = ⊤) (ht₁ : ∀ y, L.coord₁ y = t₁ • y)
  (hx₁ : ∀ y, ξ.op₁ y = x₁ • y)

include hξ h₀ ht₀ hx₀ h₁ ht₁ hx₁

/-- **Zeros over a point.** Let the symbol have finitely many zeros over `p` on the support, and let
`p` be minimal among the points with zeros over them. If the cohomology in degrees `-1` and `0` has
the same length at `p`, the zeros over `p` are components of the support. -/
theorem mem_minimalPrimes (p : PrimeSpectrum S)
    (hp₀ : ∀ q ∈ Module.support T₀ N₀, x₀ ∈ q.asIdeal → q.comap (algebraMap S T₀) ≤ p →
      q.comap (algebraMap S T₀) = p)
    (hp₁ : ∀ q ∈ Module.support T₁ N₁, x₁ ∈ q.asIdeal → q.comap (algebraMap S T₁) ≤ p →
      q.comap (algebraMap S T₁) = p)
    {g₀ : S[X]} (hg₀ : g₀ ∉ p.asIdeal.map C) {a₀ : T₀}
    (hga₀ : aeval t₀ g₀ + a₀ * x₀ ∈ Module.annihilator T₀ N₀)
    {g₁ : S[X]} (hg₁ : g₁ ∉ p.asIdeal.map C) {a₁ : T₁}
    (hga₁ : aeval t₁ g₁ + a₁ * x₁ ∈ Module.annihilator T₁ N₁)
    (h : Module.length (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal (LinearMap.ker ξ.d)) =
      Module.length (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal (ξ.d.Homology ξ.e))) :
    (∀ q ∈ Module.support T₀ N₀, x₀ ∈ q.asIdeal → q.comap (algebraMap S T₀) = p →
      q.asIdeal ∈ (Module.annihilator T₀ N₀).minimalPrimes) ∧
    (∀ q ∈ Module.support T₁ N₁, x₁ ∈ q.asIdeal → q.comap (algebraMap S T₁) = p →
      q.asIdeal ∈ (Module.annihilator T₁ N₁).minimalPrimes) := by
  have : Algebra.FiniteType S T₀ := ⟨Subalgebra.fg_def.2 ⟨_, Set.toFinite _, h₀⟩⟩
  have : Algebra.FiniteType S T₁ := ⟨Subalgebra.fg_def.2 ⟨_, Set.toFinite _, h₁⟩⟩
  have := Algebra.FiniteType.isNoetherianRing S T₀
  have := Algebra.FiniteType.isNoetherianRing S T₁
  -- the fibres are finite
  have hl₀ : ∀ q ∈ support T₀ N₀, x₀ ∈ q.asIdeal → lengthAt p.asIdeal (T₀ ⧸ q.asIdeal) ≠ ⊤ :=
    fun q hq hx => lengthAt_quotient_prime_ne_top p h₀ hx hg₀
      ((Submodule.add_mem_iff_left _ (q.asIdeal.mul_mem_left a₀ hx)).1
        (annihilator_le_of_mem_support hq hga₀)) (hp₀ q hq hx)
  have hl₁ : ∀ q ∈ support T₁ N₁, x₁ ∈ q.asIdeal → lengthAt p.asIdeal (T₁ ⧸ q.asIdeal) ≠ ⊤ :=
    fun q hq hx => lengthAt_quotient_prime_ne_top p h₁ hx hg₁
      ((Submodule.add_mem_iff_left _ (q.asIdeal.mul_mem_left a₁ hx)).1
        (annihilator_le_of_mem_support hq hga₁)) (hp₁ q hq hx)
  obtain ⟨n, hn₀, hn₁⟩ := ((eventually_ker_pow_succ_le hx₀).and
    (eventually_ker_pow_succ_le hx₁)).exists
  have hk₀ := lengthAt_ker_ne_top p hx₀ hl₀
  have hk₁ := lengthAt_ker_ne_top p hx₁ hl₁
  have hc₀ := lengthAt_coker_ne_top p hx₀ hl₀
  have hc₁ := lengthAt_coker_ne_top p hx₁ hl₁
  have hq₀ := lengthAt_quotient_range p.asIdeal hn₀ hk₀
  have hq₁ := lengthAt_quotient_range p.asIdeal hn₁ hk₁
  -- the two charts and their intersection
  have hcomm₀ : Commute ξ.op₀ L.coord₀ := LinearMap.ext fun y => by
    simp [hx₀, ht₀, smul_smul, mul_comm]
  have hcomm₁ : Commute ξ.op₁ L.coord₁ := LinearMap.ext fun y => by
    simp [hx₁, ht₁, smul_smul, mul_comm]
  have hcomm : Commute ξ.op L.coord.toLinearMap := LinearMap.ext hξ
  have hi₀ : ∀ y, ∃ (i : ℕ) (m : N₀), L.res₀ m = (L.coord.toLinearMap ^ i) y := fun y => by
    obtain ⟨i, m, h⟩ := L.exists_res₀ y
    exact ⟨i, m, by rw [h, LinearEquiv.pow_apply, End.pow_apply]; rfl⟩
  have hi₁ : ∀ y, ∃ (i : ℕ) (m : N₁), L.res₁ m = (L.coord.symm.toLinearMap ^ i) y := fun y => by
    obtain ⟨i, m, rfl⟩ := L.exists_res₁ y
    refine ⟨i, m, ?_⟩
    rw [LinearEquiv.pow_apply, End.pow_apply]
    exact (Function.LeftInverse.iterate L.coord.symm_apply_apply i _).symm
  have hk := lengthAt_ker_le p.asIdeal L.coord.bijective (e := 1) Function.injective_id
    L.res₀_coord₀ hi₀ L.exists_coord₀ ξ.res₀_op₀ hcomm₀ hcomm (Commute.one_left _) hk₀
  have hn := ker_pow_succ_le L.coord.bijective (e := 1) Function.injective_id L.res₀_coord₀ hi₀
    L.exists_coord₀ ξ.res₀_op₀ hcomm₀ hcomm (Commute.one_left _) hn₀
  have hq := lengthAt_quotient_range p.asIdeal hn (ne_top_of_le_ne_top hk₀ hk)
  have hqq₀ := lengthAt_off_le p.asIdeal L.coord.bijective (e := 1) Function.injective_id
    L.res₀_coord₀ hi₀ ξ.res₀_op₀ hcomm (Commute.one_left _) (n := n)
    (ne_top_of_le_ne_top hc₀ (hq₀ ▸ le_add_self))
  have hqq₁ := lengthAt_off_le p.asIdeal (f := L.res₁) (x₀ := ξ.op₁) (t₀ := L.coord₁) (x := ξ.op)
    L.coord.symm.bijective (t := L.coord.symm.toLinearMap)
    (e := -(L.coord.toLinearMap * L.coord.toLinearMap)) (n := n)
    (fun _ _ h => L.coord.injective (L.coord.injective (neg_injective h)))
    (fun m => (L.coord.symm_apply_eq.2 (L.coord_res₁ m).symm).symm) hi₁ ξ.res₁_op₁
    (LinearMap.ext fun y => L.coord.injective (by simp [← hξ]))
    (hcomm.symm.mul_left hcomm.symm).neg_left
    (ne_top_of_le_ne_top hc₁ (hq₁ ▸ le_add_self))
  have hle := ξ.lengthAt_le p.asIdeal
  have hd := ξ.lengthAt_ker_d_le p.asIdeal
  rw [lengthAt, h] at hd
  rw [hq, hq₀, hq₁, lengthAt, h] at hle
  have h0 := eq_zero_of_add_le (ne_top_of_le_ne_top (WithTop.add_ne_top.2 ⟨hk₀, hk₁⟩) hd) hk₀ hk₁
    (ne_top_of_le_ne_top hk₀ hk) (WithTop.add_ne_top.1 (hq₀ ▸ hc₀)).2
    (WithTop.add_ne_top.1 (hq₁ ▸ hc₁)).2 hle hqq₀ hqq₁
  exact ⟨fun q hq hx hqp => mem_minimalPrimes_annihilator p hx₀ h0.1 hl₀ hq hx hqp.le,
    fun q hq hx hqp => mem_minimalPrimes_annihilator p hx₁ h0.2 hl₁ hq hx hqp.le⟩

end LineSheaf.FormMap
