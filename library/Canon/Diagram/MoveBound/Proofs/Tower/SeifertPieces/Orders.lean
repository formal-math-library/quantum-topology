/-
The exceptional orders of a level: under a map of levels and from the bordered group.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Level
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.ConeOrders

/-!
# The exceptional orders of a level

A map of levels that carries fibre to fibre, is injective on groups and meets every conjugacy class
of torsion modulo the fibre keeps the exceptional orders: this is the case for the inclusion of a
piece cut along an annulus, as such an element fixes a point of the tree of the annulus.  Where the
group is a bordered Seifert group, the orders are one and the divisors of the cone orders.

## Main results

* `LowDimensionalTopology.Tower.fibreOrders_subset_of_map`, `LowDimensionalTopology.Tower.mem_fibreOrders_of_dvd`.
* `LowDimensionalTopology.Tower.fibreOrders_eq_of_map`: the orders are kept.
* `LowDimensionalTopology.Tower.mem_fibreOrders_iff`: the orders from the bordered group.
-/

open Set
open FundamentalGroup (fundamentalGroupMulEquivOfPath mapOfEq)
open LowDimensionalTopology.SeifertBordered

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X X₁ : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {h₁ : ∀ x : X₁, FundamentalGroup X₁ x}

/-- A bijection of groups that carries a generator to a generator keeps exponents into the
powers. -/
theorem pow_mem_zpowers_map_iff {G H : Type*} [Group G] [Group H] (F : G →* H)
    (hF : Function.Injective F) {c : G} {d : H} (hc : F c = d) (a : G) (k : ℕ) :
    F a ^ k ∈ Subgroup.zpowers d ↔ a ^ k ∈ Subgroup.zpowers c := by
  rw [← map_pow, ← hc, ← MonoidHom.map_zpowers, Subgroup.mem_map_iff_mem hF]

/-- The exceptional orders are read at any one point. -/
theorem mem_fibreOrders_iff_at (hh : IsFibreClass X h) (hX : IsPathConnected X) (x₀ : X) {k : ℕ} :
    k ∈ fibreOrders h ↔ 0 < k ∧ ∃ a : FundamentalGroup X x₀, a ^ k ∈ Subgroup.zpowers (h x₀) ∧
      ∀ m, 0 < m → a ^ m ∈ Subgroup.zpowers (h x₀) → k ≤ m := by
  refine ⟨?_, fun ⟨hk, a, ha⟩ => ⟨hk, x₀, a, ha⟩⟩
  rintro ⟨hk, x, a, ha, hmin⟩
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1 hX
  let F := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)
  have hF : ∀ m : ℕ, F a ^ m ∈ Subgroup.zpowers (h x₀) ↔ a ^ m ∈ Subgroup.zpowers (h x) :=
    pow_mem_zpowers_map_iff F.toMonoidHom F.injective (hh.natural x x₀ _) a
  exact ⟨hk, F a, (hF k).2 ha, fun m hm hmem => hmin m hm ((hF m).1 hmem)⟩

/-- An injective map, fibre to fibre, keeps every order. -/
theorem fibreOrders_subset_of_map (f : C(X₁, X)) (hf : ∀ x, mapOfEq f rfl (h₁ x) = h (f x))
    (hinj : ∀ x, Function.Injective (mapOfEq f (rfl : f x = f x))) :
    fibreOrders h₁ ⊆ fibreOrders h := by
  rintro k ⟨hk, x, a, ha, hmin⟩
  have hF := pow_mem_zpowers_map_iff (mapOfEq f rfl) (hinj x) (hf x) a
  exact ⟨hk, f x, mapOfEq f rfl a, (hF k).2 ha, fun m hm hmem => hmin m hm ((hF m).1 hmem)⟩

/-- The orders are closed under divisors. -/
theorem mem_fibreOrders_of_dvd {k n : ℕ} (hk : k ∈ fibreOrders h) (hn : n ∣ k) :
    n ∈ fibreOrders h := by
  obtain ⟨hk0, x, a, ha, hmin⟩ := hk
  obtain ⟨j, rfl⟩ := hn
  obtain ⟨hn0, hj0⟩ : 0 < n ∧ 0 < j := CanonicallyOrderedAdd.mul_pos.1 hk0
  refine ⟨hn0, x, a ^ j, by rwa [← pow_mul, mul_comm], fun m hm hmem => ?_⟩
  rw [← pow_mul] at hmem
  have := hmin (j * m) (Nat.mul_pos hj0 hm) hmem
  exact Nat.le_of_mul_le_mul_left (by rwa [mul_comm n] at this) hj0

/-- **The orders are kept** by an injective map, fibre to fibre, that meets every conjugacy class
of torsion modulo the fibre. -/
theorem fibreOrders_eq_of_map (f : C(X₁, X)) (hh : IsFibreClass X h) (hX : IsPathConnected X)
    (hf : ∀ x, mapOfEq f rfl (h₁ x) = h (f x))
    (hinj : ∀ x, Function.Injective (mapOfEq f (rfl : f x = f x)))
    (x₁ : X₁) (hell : ∀ (a : FundamentalGroup X (f x₁)) (k : ℕ), 0 < k →
      a ^ k ∈ Subgroup.zpowers (h (f x₁)) → ∃ u, u * a * u⁻¹ ∈ (mapOfEq f rfl).range) :
    fibreOrders h₁ = fibreOrders h := by
  ext k
  constructor
  · exact fun hk => fibreOrders_subset_of_map f hf hinj hk
  · intro hk'
    obtain ⟨hk, a, ha, hmin⟩ := (mem_fibreOrders_iff_at hh hX (f x₁)).1 hk'
    obtain ⟨u, b, hb⟩ := hell a k hk ha
    have hcen : MulAut.conj u (h (f x₁)) = h (f x₁) := by
      obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u)
      have hn := hh.natural (f x₁) (f x₁) l
      rwa [FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, hl] at hn
    have hconj := pow_mem_zpowers_map_iff (MulAut.conj u).toMonoidHom (MulAut.conj u).injective
      hcen a
    have hF := pow_mem_zpowers_map_iff (mapOfEq f rfl) (hinj x₁) (hf x₁) b
    have hab : ∀ m : ℕ, b ^ m ∈ Subgroup.zpowers (h₁ x₁) ↔
        a ^ m ∈ Subgroup.zpowers (h (f x₁)) := fun m => by
      rw [← hF m, ← hconj m, hb]
      rfl
    exact ⟨hk, x₁, b, (hab k).2 ha, fun m hm hmem => hmin m hm ((hab m).1 hmem)⟩

variable {ε : Bool} {g r m : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- **The orders from the bordered group**: one and the divisors of the cone orders. -/
theorem mem_fibreOrders_iff (hh : IsFibreClass X h) (hX : IsPathConnected X) {x₀ : X}
    (e : FundamentalGroup X x₀ ≃* BorderedGroup ε g (m + 1) α β)
    (he : Subgroup.zpowers (e (h x₀)) = Subgroup.zpowers fibre) (hα : ∀ a, α a ≠ 0) {k : ℕ} :
    k ∈ fibreOrders h ↔ k = 1 ∨ ∃ a, k ∣ α a := by
  obtain ⟨ρ, hsurj, hker, hρu⟩ := exists_toFreeProduct ε g m α β
  have hmem : ∀ (a : FundamentalGroup X x₀) (n : ℕ),
      a ^ n ∈ Subgroup.zpowers (h x₀) ↔ ρ (e a) ^ n = 1 := fun a n => by
    rw [← pow_mem_zpowers_map_iff e.toMonoidHom e.injective (d := e (h x₀)) rfl, he, ← hker,
      MonoidHom.mem_ker, map_pow]
    rfl
  rw [mem_fibreOrders_iff_at hh hX x₀]
  constructor
  · rintro ⟨hk, a, ha, hmin⟩
    have hord : orderOf (ρ (e a)) = k := (orderOf_eq_iff hk).2
      ⟨(hmem a k).1 ha, fun n hn hn0 h1 => absurd (hmin n hn0 ((hmem a n).2 h1)) (by omega)⟩
    rcases exists_dvd_cone_of_isOfFinOrder (orderOf_pos_iff.1 (hord.symm ▸ hk)) with h1 | h1
    · exact .inl (by rw [← hord, h1, orderOf_one])
    · exact .inr (hord ▸ h1)
  · intro hk
    obtain ⟨hk0, z, hz⟩ : 0 < k ∧ ∃ z : FactorProduct ε g m α, orderOf z = k := by
      rcases hk with rfl | ⟨a, ha⟩
      · exact ⟨one_pos, 1, orderOf_one⟩
      · refine ⟨Nat.pos_of_ne_zero fun h0 => hα a ?_, factorUnit (.inl a) ^ (α a / k), ?_⟩
        · subst h0
          simpa using ha
        · rw [orderOf_pow_of_dvd (Nat.div_ne_zero_iff.2 ⟨fun h0 => hα a (by
            subst h0; simpa using ha), Nat.le_of_dvd (Nat.pos_of_ne_zero (hα a)) ha⟩)
            ((orderOf_factorUnit_inl (m := m) a).symm ▸ Nat.div_dvd_of_dvd ha),
            orderOf_factorUnit_inl, Nat.div_div_self ha (hα a)]
    obtain ⟨y, rfl⟩ := hsurj z
    obtain ⟨a, rfl⟩ := e.surjective y
    subst hz
    exact ⟨hk0, a, (hmem a _).2 (pow_orderOf_eq_one _),
      fun n hn hn' => Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one ((hmem a n).1 hn'))⟩

end LowDimensionalTopology.Tower
