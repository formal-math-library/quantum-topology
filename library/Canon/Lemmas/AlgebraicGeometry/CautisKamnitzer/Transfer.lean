/-
Chains inside the kernel of a power of `z`.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Chains

/-!
# Chains inside `ker z^k`

For `k ≤ N` the chains in `A^{2N}` whose members lie in `ker z^k` are the chains in `A^{2k}`,
through the inclusion of the first `k` coordinates of each block.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A B : Type} [CommRing A] [CommRing B] {k N N' n : ℕ}

/-- The inclusion of the first `k` coordinates of each block. -/
def coordExtend (A : Type) [CommRing A] (k N : ℕ) :
    (Fin 2 × Fin k → A) →ₗ[A] (Fin 2 × Fin N → A) where
  toFun v p := if h : (p.2 : ℕ) < k then v (p.1, ⟨p.2, h⟩) else 0
  map_add' v w := by funext p; by_cases h : (p.2 : ℕ) < k <;> simp [h]
  map_smul' c v := by funext p; by_cases h : (p.2 : ℕ) < k <;> simp [h]

theorem coordExtend_apply (v : Fin 2 × Fin k → A) (b : Fin 2) (j : Fin N) :
    coordExtend A k N v (b, j) = if h : (j : ℕ) < k then v (b, ⟨j, h⟩) else 0 :=
  rfl

theorem coordExtend_self (v : Fin 2 × Fin k → A) : coordExtend A k k v = v := by
  funext ⟨b, j⟩
  rw [coordExtend_apply, dif_pos j.2]

theorem comp_coordExtend (f : A →+* B) (v : Fin 2 × Fin k → A) :
    f ∘ coordExtend A k N v = coordExtend B k N (f ∘ v) := by
  funext ⟨b, j⟩
  simp only [Function.comp_apply, coordExtend_apply]
  split_ifs <;> simp

theorem coordExtend_funLeft (h : k ≤ N) (v : Fin 2 × Fin k → A) :
    LinearMap.funLeft A A (Prod.map id (Fin.castLE h)) (coordExtend A k N v) = v := by
  funext ⟨b, j⟩
  rw [LinearMap.funLeft_apply, Prod.map_apply, id, coordExtend_apply, dif_pos (by simp)]
  rfl

theorem coordExtend_injective (h : k ≤ N) : Function.Injective (coordExtend A k N) :=
  Function.LeftInverse.injective (coordExtend_funLeft h)

theorem range_coordExtend (h : k ≤ N) :
    LinearMap.range (coordExtend A k N) = LinearMap.ker (shift A N ^ k) := by
  refine le_antisymm ?_ fun v hv => ⟨LinearMap.funLeft A A (Prod.map id (Fin.castLE h)) v, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact mem_ker_shift_pow.2 fun b j hj => by rw [coordExtend_apply, dif_neg (by omega)]
  · funext ⟨b, j⟩
    rw [coordExtend_apply]
    split_ifs with hj
    · rfl
    · exact (mem_ker_shift_pow.1 hv b j (by omega)).symm

theorem coordExtend_shift (h : k ≤ N) (v : Fin 2 × Fin k → A) :
    coordExtend A k N (shift A k v) = shift A N (coordExtend A k N v) := by
  funext ⟨b, j⟩
  rw [coordExtend_apply]
  by_cases h1 : (j : ℕ) + 1 < k
  · rw [dif_pos (by omega), shift_apply_of_lt _ _ _ h1,
      shift_apply_of_lt _ _ _ (show (j : ℕ) + 1 < N by omega), coordExtend_apply, dif_pos h1]
  · by_cases h2 : (j : ℕ) + 1 < N
    · rw [shift_apply_of_lt _ _ _ h2, coordExtend_apply, dif_neg h1]
      split_ifs with h3
      · exact shift_apply_of_le _ _ _ (Nat.le_of_not_lt h1)
      · rfl
    · rw [shift_apply_of_le _ _ _ (Nat.le_of_not_lt h2)]
      split_ifs with h3
      · exact shift_apply_of_le _ _ _ (Nat.le_of_not_lt h1)
      · rfl

theorem coordMap_map_coordExtend (f : A →+* B) (S : Submodule A (Fin 2 × Fin k → A)) :
    coordMap f (S.map (coordExtend A k N)) = (coordMap f S).map (coordExtend B k N) := by
  rw [coordMap, coordMap, map_span, map_coe, Set.image_image, Set.image_image]
  simp only [comp_coordExtend]

/-- The quotient by a submodule pushed into `A^{2N}`. -/
theorem nonempty_quotient_coordExtend_equiv (h : k ≤ N)
    (S : Submodule A (Fin 2 × Fin k → A)) :
    Nonempty (((Fin 2 × Fin N → A) ⧸ S.map (coordExtend A k N)) ≃ₗ[A]
      ((Fin 2 × Fin k → A) ⧸ S) × ({p : Fin 2 × Fin N // k ≤ (p.2 : ℕ)} → A)) := by
  let r := LinearMap.funLeft A A (Prod.map id (Fin.castLE h) : Fin 2 × Fin k → Fin 2 × Fin N)
  let c := LinearMap.funLeft A A (Subtype.val : {p : Fin 2 × Fin N // k ≤ (p.2 : ℕ)} → _)
  let Φ := (S.mkQ ∘ₗ r).prod c
  have hdec (v : Fin 2 × Fin N → A) (hv : ∀ p : Fin 2 × Fin N, k ≤ (p.2 : ℕ) → v p = 0) :
      coordExtend A k N (r v) = v := by
    funext ⟨b, j⟩
    rw [coordExtend_apply]
    split_ifs with hj
    · rfl
    · exact (hv _ (show k ≤ (j : ℕ) by omega)).symm
  have hker : LinearMap.ker Φ = S.map (coordExtend A k N) := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero,
      LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨r v, h1, hdec v fun p hp => congrFun h2 ⟨p, hp⟩⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨by rw [coordExtend_funLeft h w]; exact hw, funext fun p => ?_⟩
      show coordExtend A k N w (p.1.1, p.1.2) = 0
      rw [coordExtend_apply, dif_neg (Nat.not_lt.2 p.2)]
  have hsurj : Function.Surjective Φ := by
    intro ⟨a, u⟩
    obtain ⟨w, rfl⟩ := S.mkQ_surjective a
    refine ⟨fun p => if hp : (p.2 : ℕ) < k then w (p.1, ⟨p.2, hp⟩) else u ⟨p, Nat.le_of_not_lt hp⟩,
      Prod.ext (congrArg S.mkQ (funext fun p => ?_)) (funext fun p => ?_)⟩
    · exact dif_pos (show ((Fin.castLE h p.2 : Fin N) : ℕ) < k by simp)
    · exact dif_neg (Nat.not_lt.2 p.2)
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)⟩

theorem card_ge_subtype (h : k ≤ N) :
    Fintype.card {p : Fin 2 × Fin N // k ≤ (p.2 : ℕ)} = 2 * (N - k) := by
  let e : {p : Fin 2 × Fin N // k ≤ (p.2 : ℕ)} ≃ Fin 2 × Fin (N - k) :=
    { toFun := fun p => (p.1.1, ⟨(p.1.2 : ℕ) - k, by have := p.1.2.2; have := p.2; omega⟩)
      invFun := fun q => ⟨(q.1, ⟨(q.2 : ℕ) + k, by omega⟩), Nat.le_add_left k _⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Fin.ext (Nat.sub_add_cancel p.2)))
      right_inv := fun q => Prod.ext rfl (Fin.ext (Nat.add_sub_cancel _ _)) }
  rw [Fintype.card_congr e, card_index]

namespace Chain

/-- A chain in `A^{2k}` as a chain in `A^{2N}`. -/
def extend (h : k ≤ N) (L : Chain A k n) : Chain A N n where
  space i := (L.space i).map (coordExtend A k N)
  space_zero := by rw [L.space_zero, Submodule.map_bot]
  le_succ i := map_mono (L.le_succ i)
  map_shift_le i := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨shift A k v, L.shift_mem i hv, coordExtend_shift h v⟩
  finite_quotient i := inferInstance
  projective_quotient i :=
    haveI := L.projective_quotient i
    Module.Projective.of_equiv (nonempty_quotient_coordExtend_equiv h (L.space i)).some.symm
  rankAtStalk_quotient i q := by
    have : Nontrivial A :=
      ⟨⟨0, 1, fun h0 => q.2.ne_top ((Ideal.eq_top_iff_one _).2 (h0 ▸ q.asIdeal.zero_mem))⟩⟩
    have := L.finite_quotient i
    have := L.projective_quotient i
    have h1 := L.rankAtStalk_quotient i q
    rw [Module.rankAtStalk_eq_of_equiv (nonempty_quotient_coordExtend_equiv h (L.space i)).some,
      Module.rankAtStalk_prod, Pi.add_apply,
      Module.rankAtStalk_eq_finrank_of_free (M := {p : Fin 2 × Fin N // k ≤ (p.2 : ℕ)} → A),
      Pi.natCast_apply, Nat.cast_id, Module.finrank_pi, card_ge_subtype h]
    omega

theorem mem_extend_iff (h : k ≤ N) (L : Chain A k n) (i : Fin (n + 1))
    {v : Fin 2 × Fin k → A} : coordExtend A k N v ∈ (L.extend h).space i ↔ v ∈ L.space i :=
  ⟨fun ⟨_, hw, e⟩ => coordExtend_injective h e ▸ hw, mem_map_of_mem⟩

theorem extend_injective (h : k ≤ N) : Function.Injective (extend (A := A) (n := n) h) :=
  fun _ _ hL => Chain.ext (funext fun i => map_injective_of_injective (coordExtend_injective h)
    (congrArg (fun K : Chain A N n => K.space i) hL))

theorem extend_self (L : Chain A k n) : L.extend le_rfl = L :=
  Chain.ext (funext fun i => by
    show (L.space i).map (coordExtend A k k) = L.space i
    rw [show coordExtend A k k = LinearMap.id from LinearMap.ext coordExtend_self,
      Submodule.map_id])

theorem map_extend (f : A →+* B) (h : k ≤ N) (L : Chain A k n) :
    (L.extend h).map f = (L.map f).extend h :=
  Chain.ext (funext fun i => coordMap_map_coordExtend f (L.space i))

theorem exists_extend_eq (h : k ≤ N) (L : Chain A N n)
    (hL : ∀ i, L.space i ≤ LinearMap.ker (shift A N ^ k)) :
      ∃ L₀ : Chain A k n, L₀.extend h = L := by
  have hmap (i : Fin (n + 1)) :
      ((L.space i).comap (coordExtend A k N)).map (coordExtend A k N) = L.space i :=
    map_comap_eq_self (range_coordExtend (A := A) h ▸ hL i)
  have hequiv (i : Fin (n + 1)) :=
    ((Submodule.quotEquivOfEq _ _ (hmap i)).symm.trans
      (nonempty_quotient_coordExtend_equiv h _).some)
  have hproj (i : Fin (n + 1)) :
      Module.Projective A ((Fin 2 × Fin k → A) ⧸ (L.space i).comap (coordExtend A k N)) := by
    have := L.projective_quotient i
    have := Module.Projective.of_equiv (hequiv i)
    exact Module.Projective.of_split (LinearMap.inl A _ ({p : Fin 2 × Fin N // k ≤ (p.2 : ℕ)} → A))
      (LinearMap.fst A _ _) (LinearMap.fst_comp_inl A _ _)
  refine ⟨{
    space := fun i => (L.space i).comap (coordExtend A k N)
    space_zero := by
      rw [L.space_zero, comap_bot, LinearMap.ker_eq_bot]
      exact coordExtend_injective h
    le_succ := fun i => comap_mono (L.le_succ i)
    map_shift_le := fun i => map_le_iff_le_comap.2 fun v hv => by
      rw [mem_comap, mem_comap, coordExtend_shift h]
      exact L.shift_mem i hv
    finite_quotient := fun i => inferInstance
    projective_quotient := hproj
    rankAtStalk_quotient := fun i q => ?_ }, Chain.ext (funext hmap)⟩
  have : Nontrivial A :=
    ⟨⟨0, 1, fun h0 => q.2.ne_top ((Ideal.eq_top_iff_one _).2 (h0 ▸ q.asIdeal.zero_mem))⟩⟩
  have := hproj i
  have h1 := L.rankAtStalk_quotient i q
  rw [Module.rankAtStalk_eq_of_equiv (hequiv i), Module.rankAtStalk_prod, Pi.add_apply,
    Module.rankAtStalk_eq_finrank_of_free (M := {p : Fin 2 × Fin N // k ≤ (p.2 : ℕ)} → A),
    Pi.natCast_apply, Nat.cast_id, Module.finrank_pi, card_ge_subtype h] at h1
  omega

/-- When `n ≤ k` every chain of length `n` comes from `A^{2k}`. -/
theorem exists_extend_eq_of_le (h : k ≤ N) (hn : n ≤ k) (L : Chain A N n) :
    ∃ L₀ : Chain A k n, L₀.extend h = L :=
  L.exists_extend_eq h fun i _ hv => mem_ker_shift_pow.2 fun b j hj =>
    mem_ker_shift_pow.1 (L.space_le_ker_shift_pow_length i hv) b j (hn.trans hj)

theorem agreeBelow_extend (h : k ≤ N) (h' : k ≤ N') (L : Chain A k n) :
    AgreeBelow k (L.extend h) (L.extend h') := by
  intro i v v' hv hv' hvv
  obtain ⟨w, rfl⟩ : v ∈ LinearMap.range (coordExtend A k N) := by
    rw [range_coordExtend h]
    exact mem_ker_shift_pow.2 hv
  obtain rfl : v' = coordExtend A k N' w := by
    funext ⟨b, j⟩
    rw [coordExtend_apply]
    split_ifs with hj
    · rw [← hvv b ⟨j, hj.trans_le h⟩ j rfl, coordExtend_apply, dif_pos hj]
    · exact hv' b j (Nat.le_of_not_lt hj)
  rw [mem_extend_iff, mem_extend_iff]

end Chain

end CautisKamnitzer
