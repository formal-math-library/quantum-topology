/-
Inverses for the connected sum of knots, up to the relation between closures of braids that
differ by a pure braid deep in the lower central series.
-/
import Canon.Lemmas.Braid.ClosedBraid.BlockCrossingSum
import Canon.Lemmas.Braid.GammaGroup.Congruence
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Canon.Lemmas.Knot.ConnectedSumExistence

/-!
# Inverses up to the relation `R_n`

Every knot `K` has an inverse for the connected sum up to the relation `Braid.ClosureGammaRel n`:
there is a knot `K'` such that a connected sum of `K` and `K'` is related to the unknot.

Every knot is the closure of a braid `x * c_N`, with `x` pure and `c_N` the cycle braid
(`Braid.exists_conj_eq_pure_mul`). The proof is a downward induction on the term `γ_d` of the
lower central series of the pure braid group that contains `x`; for `d = n` the closure of
`x * c_N` is related to the closure of `c_N`, the unknot. For the step let
`Ĉ = (c_N ⊗ c_N) σ_{N-1}` on `2N` strands, which is conjugate to `c_{2N}`. Its `N`-th power
carries the first block of `N` strands to the second one, so that `Ĉ ^ N (x ⊗ 1) Ĉ ^ (-N)` is
`1 ⊗ t x t⁻¹` modulo `γ_{d+1}` for a braid `t` that does not depend on `x`
(`Braid.exists_blockSwap`). With `x' = (t x t⁻¹)⁻¹` and `g` the product of the conjugates of
`x ⊗ 1` by the powers `Ĉ ^ i`, `i < N`, the braid `(x c_N ⊗ x' c_N) σ_{N-1}`, whose closure is a
connected sum of the closures of `x c_N` and of `x' c_N`, is the conjugate by `g` of `r * Ĉ`,
where `r = g⁻¹ (x ⊗ x') (Ĉ g Ĉ⁻¹)` lies in `γ_{d+1}` by an exact telescoping identity
(`Braid.telescope`). So the induction hypothesis applies to this connected sum, and the
associativity of the connected sum ends the step.

## Main statements

* `Braid.telescope`: the telescoping identity in a group.
* `Braid.exists_blockSwap`: the `N`-th power of `Ĉ` swaps the two blocks modulo one more step
  of the lower central series.
* `Braid.isConnectedSum_of_isClosure_shiftHom`: the closure of `(b₁ ⊗ b₂) σ` is a connected sum
  of the closures of `b₁` and `b₂`.
* `Braid.ClosureGammaRel.exists_inverse`: inverses up to `R_n`.
-/

open scoped Manifold

namespace Braid

/-! ### The telescope -/

/-- **The telescope.** With `g = X₀ X₁ ⋯ X_{M-1}`, where `X_i = C ^ i * X * (C ^ i)⁻¹`, one has
`g⁻¹ * X * (C * g * C⁻¹) = C ^ M * X * (C ^ M)⁻¹`: the conjugate of `g` by `C` is the product
`X₁ ⋯ X_M`, and all factors but the last cancel. -/
theorem telescope {G : Type*} [Group G] (X C : G) (M : ℕ) :
    (((List.range M).map fun i => C ^ i * X * (C ^ i)⁻¹).prod)⁻¹ * X *
      (C * ((List.range M).map fun i => C ^ i * X * (C ^ i)⁻¹).prod * C⁻¹) =
        C ^ M * X * (C ^ M)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    set g := ((List.range M).map fun i => C ^ i * X * (C ^ i)⁻¹).prod with hg
    have e : (g * (C ^ M * X * (C ^ M)⁻¹))⁻¹ * X * (C * (g * (C ^ M * X * (C ^ M)⁻¹)) * C⁻¹) =
        (C ^ M * X * (C ^ M)⁻¹)⁻¹ * (g⁻¹ * X * (C * g * C⁻¹)) *
          (C ^ (M + 1) * X * (C ^ (M + 1))⁻¹) := by
      rw [pow_succ']
      group
    rw [e, ih]
    group

/-! ### The block swap -/

/-- **Block swap.** The `N`-th power of `Ĉ = (c_N ⊗ c_N) σ_{N-1}` carries a braid of the first
block of `N` strands to the second block, up to a conjugation in the block and one more step
of the lower central series of the pure braid group: the conjugation is by the cycle braid
`c_N`, since `c_{2N} ^ N` and the crossing of the two blocks have the same permutation. -/
theorem exists_blockSwap (N : ℕ) (hN : 1 ≤ N) :
    ∃ t : BraidGroup N, ∀ (j : ℕ) (x : BraidGroup N),
      x ∈ (PureBraidGroup N).lowerCentralSeries j →
        doubleCycle N ^ N * BraidGroup.shiftHom 0 (N := N + N) (by omega) x *
            (doubleCycle N ^ N)⁻¹ *
          (BraidGroup.shiftHom N (N := N + N) (by omega) (t * x * t⁻¹))⁻¹ ∈
            (PureBraidGroup (N + N)).lowerCentralSeries (j + 1) := by
  refine ⟨cycleBraid N, fun j x hx => ?_⟩
  have h0 : 0 + N ≤ N + N := by omega
  have hNN : N + N ≤ N + N := le_rfl
  set s₀ := blockCrossing N N with hs₀
  set B := BraidGroup.shiftHom N hNN (cycleBraid N) with hB
  set C₀ := BraidGroup.shiftHom 0 h0 (cycleBraid N) with hC₀
  set X := BraidGroup.shiftHom 0 h0 x with hX
  -- the `N`-th power of the cycle braid on `2N` strands is the block crossing times a pure braid
  set q₀ := s₀⁻¹ * cycleBraid (N + N) ^ N with hq₀
  have hq₀mem : q₀ ∈ (PureBraidGroup (N + N)).lowerCentralSeries 0 := by
    rw [Subgroup.lowerCentralSeries_zero, PureBraidGroup, MonoidHom.mem_ker, hq₀, map_mul,
      map_inv, map_pow, toPerm_cycleBraid, hs₀, toPerm_blockCrossing, inv_mul_cancel]
  have hsC : s₀ * C₀ = B * s₀ := (BraidGroup.shiftHom_mul_blockCrossing N N (cycleBraid N)).symm
  have hD : doubleCycle N ^ N = s₀ * C₀ * q₀ * B⁻¹ := by
    rw [doubleCycle_eq_conj N hN, ← hB, conj_pow, hsC, hq₀]
    group
  have hXB : B⁻¹ * X * B = X := by
    have h := (commute_shiftHom h0 hNN (by omega) x (cycleBraid N)).eq
    rw [← hX, ← hB] at h
    rw [mul_assoc, h, inv_mul_cancel_left]
  have hXmem : X ∈ (PureBraidGroup (N + N)).lowerCentralSeries j :=
    shiftHom_mem_lowerCentralSeries 0 _ hx
  have hκ : q₀ * X * q₀⁻¹ * X⁻¹ ∈ (PureBraidGroup (N + N)).lowerCentralSeries (j + 1) := by
    have h := commutatorElement_mem_lowerCentralSeries_add (PureBraidGroup (N + N)) hq₀mem hXmem
    rwa [zero_add] at h
  have hS : BraidGroup.shiftHom N hNN (cycleBraid N * x * (cycleBraid N)⁻¹) =
      s₀ * (C₀ * X * C₀⁻¹) * s₀⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, hC₀, hX, ← map_inv, ← map_mul, ← map_mul, hs₀]
    exact BraidGroup.shiftHom_mul_blockCrossing N N _
  have key : doubleCycle N ^ N * X * (doubleCycle N ^ N)⁻¹ *
      (BraidGroup.shiftHom N hNN (cycleBraid N * x * (cycleBraid N)⁻¹))⁻¹ =
        s₀ * C₀ * (q₀ * X * q₀⁻¹ * X⁻¹) * (s₀ * C₀)⁻¹ := by
    have e : doubleCycle N ^ N * X * (doubleCycle N ^ N)⁻¹ =
        s₀ * C₀ * q₀ * (B⁻¹ * X * B) * q₀⁻¹ * (s₀ * C₀)⁻¹ := by
      rw [hD]
      group
    rw [e, hXB, hS]
    group
  rw [key]
  exact (lowerCentralSeries_pureBraidGroup_normal (N + N) (j + 1)).conj_mem _ hκ _

/-! ### The closure of two blocks joined by a crossing -/

/-- The closure of `(b₁ ⊗ b₂) σ_k`, two braids side by side on `k + 1` and on `l + 1` strands
joined by one crossing, is a connected sum of the closures of `b₁` and of `b₂`. -/
theorem isConnectedSum_of_isClosure_shiftHom {k l : ℕ} {b₁ : BraidGroup (k + 1)}
    {b₂ : BraidGroup (l + 1)}
    {K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsClosure b₁ K₁) (h₂ : IsClosure b₂ K₂)
    (h : IsClosure (BraidGroup.shiftHom 0 (N := k + 1 + (l + 1)) (by omega) b₁ *
      BraidGroup.shiftHom (k + 1) (N := k + 1 + (l + 1)) le_rfl b₂ *
        BraidGroup.σNat (k + 1 + (l + 1)) k) K) :
    Knot.IsConnectedSum K₁ K₂ K := by
  obtain ⟨y₁, rfl⟩ := BraidGroup.mk_surjective (k + 1) b₁
  obtain ⟨u₁, rfl⟩ : ∃ w, FreeGroup.mk w = y₁ := Quot.exists_rep y₁
  obtain ⟨y₂, rfl⟩ := BraidGroup.mk_surjective (l + 1) b₂
  obtain ⟨u₂, rfl⟩ : ∃ w, FreeGroup.mk w = y₂ := Quot.exists_rep y₂
  refine isConnectedSum_of_isClosure_blockCrossing u₁ u₂ true h₁ h₂ ?_
  rw [mk_blockCrossing, if_pos rfl, zpow_one]
  exact h

/-! ### Inverses -/

/-- The closure of `x * c_N`, with `x` in the term `d` of the lower central series of the pure
braid group, has an inverse for the connected sum up to `R_n`. The induction runs downwards on
`d`, from `n - 1`, where the closure is related to the unknot; the number `e` bounds the distance
of `d` from `n - 1`. -/
theorem exists_inverse_of_mem_lowerCentralSeries (n : ℕ) :
    ∀ (e d N : ℕ) (x : BraidGroup N)
      (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      n - 1 ≤ d + e → x ∈ (PureBraidGroup N).lowerCentralSeries d →
        IsClosure (x * cycleBraid N) K →
          ∃ K' K'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            Knot.IsConnectedSum K K' K'' ∧ ClosureGammaRel n K'' Knot.unknot := by
  intro e
  induction e with
  | zero =>
    intro d N x K hde hx hK
    have hN : 1 ≤ N := Vassiliev.one_le_of_isClosure hK
    have hx' : x⁻¹ ∈ (PureBraidGroup N).lowerCentralSeries (n - 1) :=
      inv_mem (Subgroup.lowerCentralSeries_antitone _ (by omega) hx)
    refine ⟨Knot.unknot, K, Knot.isConnectedSum_unknot_right K, N, x * cycleBraid N, x⁻¹, hx',
      hK, ?_⟩
    rw [inv_mul_cancel_left]
    exact isClosure_cycleBraid_unknot N hN
  | succ e ih =>
    intro d N x K hde hx hK
    have hN : 1 ≤ N := Vassiliev.one_le_of_isClosure hK
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    obtain ⟨t, ht⟩ := exists_blockSwap (k + 1) hN
    have h0 : 0 + (k + 1) ≤ k + 1 + (k + 1) := by omega
    have hNN : k + 1 + (k + 1) ≤ k + 1 + (k + 1) := le_rfl
    have hnorm : ∀ j, ((PureBraidGroup (k + 1 + (k + 1))).lowerCentralSeries j).Normal :=
      fun j => lowerCentralSeries_pureBraidGroup_normal _ j
    -- the inverse block `x'` and the two blocks in the braid group on `2N` strands
    set x' := (t * x * t⁻¹)⁻¹ with hx'
    have hx'mem : x' ∈ (PureBraidGroup (k + 1)).lowerCentralSeries d :=
      inv_mem ((lowerCentralSeries_pureBraidGroup_normal (k + 1) d).conj_mem x hx t)
    set X := BraidGroup.shiftHom 0 h0 x with hX
    set X' := BraidGroup.shiftHom (k + 1) hNN x' with hX'
    set B := BraidGroup.shiftHom (k + 1) hNN (cycleBraid (k + 1)) with hB
    set D := doubleCycle (k + 1) with hD
    set g := ((List.range (k + 1)).map fun i => D ^ i * X * (D ^ i)⁻¹).prod with hg
    set r := g⁻¹ * (X' * X) * (D * g * D⁻¹) with hr
    have hXmem : X ∈ (PureBraidGroup (k + 1 + (k + 1))).lowerCentralSeries d :=
      shiftHom_mem_lowerCentralSeries 0 h0 hx
    have hX'mem : X' ∈ (PureBraidGroup (k + 1 + (k + 1))).lowerCentralSeries d :=
      shiftHom_mem_lowerCentralSeries (k + 1) hNN hx'mem
    have hgmem : g ∈ (PureBraidGroup (k + 1 + (k + 1))).lowerCentralSeries d := by
      refine Subgroup.list_prod_mem _ fun y hy => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact (hnorm d).conj_mem _ hXmem _
    -- `r` lies one step deeper: the telescope and the block swap
    have hrmem : r ∈ (PureBraidGroup (k + 1 + (k + 1))).lowerCentralSeries (d + 1) := by
      have hinv : BraidGroup.shiftHom (k + 1) hNN (t * x * t⁻¹) = X'⁻¹ := by
        rw [hX', hx', map_inv, inv_inv]
      have htel := telescope X D (k + 1)
      rw [← hg] at htel
      have e1 : r = g⁻¹ * X' * g⁻¹⁻¹ * X'⁻¹ * (X' * (D ^ (k + 1) * X * (D ^ (k + 1))⁻¹ *
          (BraidGroup.shiftHom (k + 1) hNN (t * x * t⁻¹))⁻¹) * X'⁻¹) := by
        rw [hinv, ← htel, hr]
        group
      rw [e1]
      refine mul_mem ?_ ((hnorm (d + 1)).conj_mem _ (ht d x hx) _)
      have h := commutatorElement_mem_lowerCentralSeries_add (PureBraidGroup (k + 1 + (k + 1)))
        (i := 0) (inv_mem (Subgroup.lowerCentralSeries_antitone _ (Nat.zero_le d) hgmem)) hX'mem
      rwa [zero_add] at h
    -- the braid `(x c ⊗ x' c) σ` is the conjugate of `r * D` by `g`
    have hY : BraidGroup.shiftHom 0 h0 (x * cycleBraid (k + 1)) *
        BraidGroup.shiftHom (k + 1) hNN (x' * cycleBraid (k + 1)) *
          BraidGroup.σNat (k + 1 + (k + 1)) k = g * (r * D) * g⁻¹ := by
      have hcomm := (commute_shiftHom h0 hNN (by omega) (x * cycleBraid (k + 1)) x').eq
      have hD' : D = BraidGroup.shiftHom 0 h0 (cycleBraid (k + 1)) * B *
          BraidGroup.σNat (k + 1 + (k + 1)) k := rfl
      have e : g * (r * D) * g⁻¹ = X' * X * D := by
        rw [hr]
        group
      rw [e, hD', map_mul _ x', ← mul_assoc, hcomm, map_mul _ x]
      simp only [mul_assoc]
      rfl
    -- and `r * D` is the conjugate of `B⁻¹ r B * c_{2N}` by `B`
    set c₂ := cycleBraid (k + 1 + (k + 1)) with hc₂
    have hpmem : B⁻¹ * r * B ∈ (PureBraidGroup (k + 1 + (k + 1))).lowerCentralSeries (d + 1) :=
      (hnorm (d + 1)).conj_mem' r hrmem B
    have hDconj : g * (r * D) * g⁻¹ = g * B * (B⁻¹ * r * B * c₂) * (g * B)⁻¹ := by
      have e : D = B * c₂ * B⁻¹ := doubleCycle_eq_conj _ hN
      rw [e]
      group
    -- a knot `K'` that closes `x' c` and a knot `K''` that closes `(x c ⊗ x' c) σ`
    have hcyc' : ∀ i j : Fin (k + 1),
        (BraidGroup.toPerm (k + 1) (x' * cycleBraid (k + 1))).SameCycle i j := by
      intro i j
      have hpure : BraidGroup.toPerm (k + 1) x' = 1 :=
        Subgroup.lowerCentralSeries_le_self _ d hx'mem
      rw [map_mul, hpure, one_mul]
      exact sameCycle_toPerm_cycleBraid (k + 1) i j
    obtain ⟨K', hK'⟩ := exists_isClosure_of_sameCycle hN hcyc'
    have hcyc'' : ∀ i j : Fin (k + 1 + (k + 1)),
        (BraidGroup.toPerm (k + 1 + (k + 1)) (g * (r * D) * g⁻¹)).SameCycle i j := by
      intro i j
      have hpure : BraidGroup.toPerm (k + 1 + (k + 1)) (B⁻¹ * r * B) = 1 :=
        Subgroup.lowerCentralSeries_le_self _ (d + 1) hpmem
      rw [hDconj, map_mul, map_mul _ (g * B), map_mul _ (B⁻¹ * r * B), hpure, one_mul, map_inv]
      exact Equiv.Perm.sameCycle_conj.2 (sameCycle_toPerm_cycleBraid _ _ _)
    obtain ⟨K'', hK''⟩ := exists_isClosure_of_sameCycle (by omega) hcyc''
    -- `K''` is a connected sum of `K` and `K'`
    have hKsum : Knot.IsConnectedSum K K' K'' :=
      isConnectedSum_of_isClosure_shiftHom hK hK' (hY ▸ hK'')
    -- `K''` is a closure of `B⁻¹ r B * c_{2N}`, one step deeper
    have hK''c : IsClosure (B⁻¹ * r * B * c₂) K'' := by
      have h := hK''.conj (g * B)⁻¹
      have e : (g * B)⁻¹ * (g * B * (B⁻¹ * r * B * c₂) * (g * B)⁻¹) * (g * B)⁻¹⁻¹ =
          B⁻¹ * r * B * c₂ := by
        group
      rwa [hDconj, e] at h
    obtain ⟨L', L'', hL, hR⟩ := ih (d + 1) (k + 1 + (k + 1)) (B⁻¹ * r * B) K'' (by omega)
      hpmem hK''c
    obtain ⟨M, -, hKM⟩ := hKsum.assoc hL
    exact ⟨M, L'', hKM, hR⟩

/-- **Inverses.** Every knot has an inverse for the connected sum up to the relation `R_n`:
some connected sum of `K` with another knot is related to the unknot. -/
theorem ClosureGammaRel.exists_inverse
    (n : ℕ) (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K' K'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K K' K'' ∧ ClosureGammaRel n K'' Knot.unknot := by
  obtain ⟨N, b, hb⟩ := Vassiliev.exists_isClosure_knot K
  obtain ⟨a, q, hq, hab⟩ := exists_conj_eq_pure_mul hb (sameCycle_toPerm_cycleBraid N)
  have hK : IsClosure (q * cycleBraid N) K := hab ▸ hb.conj a
  exact exists_inverse_of_mem_lowerCentralSeries n (n - 1) 0 N q K (by omega) hq hK

end Braid
