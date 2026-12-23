/-
Chains built from sequences of members, and the calculus of preimages of members under `z`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence

/-!
# Members of chains

A sequence of submodules with the properties of the members of a chain gives a chain, and the
members of a chain may be replaced one at a time.  Members of index below `N` lie in the image of
`z`, so taking preimages under `z` loses nothing.

## Main results

* `CautisKamnitzer.Chain.exists_member_eq`: a chain with prescribed members.
* `CautisKamnitzer.Chain.exists_update`: replacing one member.
* `CautisKamnitzer.Chain.member_eq_comap_of_le`: containment in a preimage forces equality.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A B : Type} [CommRing A] [CommRing B] {N n m : ℕ}

namespace Chain

/-- The quotient by a member has the expected rank and is projective. -/
def IsMemberOfIndex (k : ℕ) (S : Submodule A (Fin 2 × Fin N → A)) : Prop :=
  Module.Projective A ((Fin 2 × Fin N → A) ⧸ S) ∧
    ∀ q : PrimeSpectrum A, Module.rankAtStalk ((Fin 2 × Fin N → A) ⧸ S) q + k = 2 * N

/-- A member is a member of its index. -/
theorem isMemberOfIndex_member (L : Chain A N n) {k : ℕ} (hk : k ≤ n) :
    IsMemberOfIndex k (L.member k) :=
  ⟨L.projective_member k, L.rankAtStalk_member hk⟩

/-- The preimage of a member of index `k < N` is a member of index `k + 2`. -/
theorem isMemberOfIndex_comap (L : Chain A N n) {k : ℕ} (hk : k ≤ n) (hN : k < N) :
    IsMemberOfIndex (k + 2) ((L.member k).comap (shift A N)) := by
  have := L.projective_member k
  obtain ⟨-, hp, hr⟩ :=
    quotient_comap_shift (show 0 < N by omega) (L.member_le_range_shift hk hN)
  refine ⟨hp, fun q => ?_⟩
  have h1 := hr q
  have h2 := L.rankAtStalk_member hk q
  omega

/-- Members of the same index, one inside the other, are equal. -/
theorem IsMemberOfIndex.eq_of_le {k : ℕ} {S T : Submodule A (Fin 2 × Fin N → A)}
    (hS : IsMemberOfIndex k S) (hT : IsMemberOfIndex k T) (h : S ≤ T) : S = T := by
  have := hS.1
  have := hT.1
  have hinj : Function.Injective (factor h) :=
    Module.injective_of_surjective_of_rankAtStalk_eq _ (factor_surjective h) fun q => by
      have h1 := hS.2 q
      have h2 := hT.2 q
      omega
  refine le_antisymm h fun v hv => ?_
  rw [← Quotient.mk_eq_zero]
  refine hinj ?_
  rw [map_zero, ← mkQ_apply, factor_mk, mkQ_apply, Quotient.mk_eq_zero]
  exact hv

/-- A member of index `k + 2` which `z` maps into a member of index `k < N` is its preimage. -/
theorem member_eq_comap_of_le (L : Chain A N n) (M : Chain A N m) {k : ℕ} (hk : k + 2 ≤ n)
    (hkm : k ≤ m) (hN : k < N) (h : (L.member (k + 2)).map (shift A N) ≤ M.member k) :
    L.member (k + 2) = (M.member k).comap (shift A N) :=
  (L.isMemberOfIndex_member hk).eq_of_le (M.isMemberOfIndex_comap hkm hN)
    (map_le_iff_le_comap.1 h)

/-- `z` maps the preimage of a member of index below `N` onto it. -/
theorem map_comap_member (L : Chain A N n) {k : ℕ} (hk : k ≤ n) (hN : k < N) :
    ((L.member k).comap (shift A N)).map (shift A N) = L.member k :=
  map_comap_eq_self (L.member_le_range_shift hk hN)

/-- The preimage of a member of index below `N - 1` lies in the image of `z`. -/
theorem comap_member_le_range (L : Chain A N n) {k : ℕ} (hk : k ≤ n) (hN : k + 2 ≤ N) :
    (L.member k).comap (shift A N) ≤ LinearMap.range (shift A N) := fun v hv => by
  refine (mem_range_shift_iff (show 0 < N by omega)).2 fun b => ?_
  have h := L.space_le_ker_shift_pow _ ((L.member_eq_space (Nat.lt_succ_of_le hk)).le hv)
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, ← LinearMap.mem_ker] at h
  exact mem_ker_shift_pow.1 h b _ (show k + 1 ≤ N - 1 by omega)

/-- Submodules inside the image of `z` with equal preimages are equal. -/
theorem eq_of_comap_eq {S T : Submodule A (Fin 2 × Fin N → A)}
    (hS : S ≤ LinearMap.range (shift A N)) (hT : T ≤ LinearMap.range (shift A N))
    (h : S.comap (shift A N) = T.comap (shift A N)) : S = T := by
  rw [← map_comap_eq_self hS, h, map_comap_eq_self hT]

/-- Members of index below `N` with equal preimages are equal. -/
theorem member_eq_of_comap_eq (L : Chain A N n) (M : Chain A N m) {k l : ℕ} (hk : k ≤ n)
    (hl : l ≤ m) (hkN : k < N) (hlN : l < N)
    (h : (L.member k).comap (shift A N) = (M.member l).comap (shift A N)) :
    L.member k = M.member l :=
  eq_of_comap_eq (L.member_le_range_shift hk hkN) (M.member_le_range_shift hl hlN) h

/-- A chain with prescribed members. -/
theorem exists_member_eq (f : ℕ → Submodule A (Fin 2 × Fin N → A)) (h0 : f 0 = ⊥)
    (hle : ∀ k < n, f k ≤ f (k + 1)) (hz : ∀ k < n, (f (k + 1)).map (shift A N) ≤ f k)
    (hf : ∀ k ≤ n, IsMemberOfIndex k (f k)) :
    ∃ L : Chain A N n, ∀ k ≤ n, L.member k = f k := by
  refine ⟨{
    space := fun i => f i
    space_zero := h0
    le_succ := fun i => hle i i.2
    map_shift_le := fun i => hz i i.2
    finite_quotient := fun i => inferInstance
    projective_quotient := fun i => (hf i (Nat.le_of_lt_succ i.2)).1
    rankAtStalk_quotient := fun i => (hf i (Nat.le_of_lt_succ i.2)).2 }, fun k hk => ?_⟩
  rw [member_eq_space _ (Nat.lt_succ_of_le hk)]

/-- A member strictly inside a chain may be replaced by another one which lies between its
neighbours and is mapped between them by `z`. -/
theorem exists_update (L : Chain A N n) {a : ℕ} (ha : a + 2 ≤ n)
    {P : Submodule A (Fin 2 × Fin N → A)} (hP : IsMemberOfIndex (a + 1) P)
    (h₁ : L.member a ≤ P) (h₂ : P ≤ L.member (a + 2)) (h₃ : P.map (shift A N) ≤ L.member a)
    (h₄ : (L.member (a + 2)).map (shift A N) ≤ P) :
    ∃ L' : Chain A N n,
      L'.member (a + 1) = P ∧ ∀ k ≤ n, k ≠ a + 1 → L'.member k = L.member k := by
  obtain ⟨L', hL'⟩ := exists_member_eq (n := n)
    (fun k => if k = a + 1 then P else L.member k)
    (by rw [if_neg (by omega), member_zero])
    (fun k hk => by
      split_ifs with e1 e2 e2
      · omega
      · rw [show k + 1 = a + 2 by omega]; exact h₂
      · rw [show k = a by omega]; exact h₁
      · exact L.member_mono k.le_succ)
    (fun k hk => by
      split_ifs with e1 e2 e2
      · omega
      · rw [show k = a by omega]; exact h₃
      · rw [show k + 1 = a + 2 by omega]; exact h₄
      · exact L.map_shift_member hk)
    (fun k hk => by
      split_ifs with e
      · exact e ▸ hP
      · exact L.isMemberOfIndex_member hk)
  exact ⟨L', (hL' _ (by omega)).trans (if_pos rfl),
    fun k hk e => (hL' k hk).trans (if_neg e)⟩

end Chain

end CautisKamnitzer
