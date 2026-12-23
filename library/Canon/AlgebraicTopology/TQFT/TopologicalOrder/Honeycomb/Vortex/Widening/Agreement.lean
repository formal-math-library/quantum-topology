import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex


namespace HoneycombLattice

theorem mem_effectiveSublattice_iff_even_add {L M : ℕ} (hL : Even L) (hM : Even M) (a b : ℤ) :
    ((a : ZMod L), (b : ZMod M)) ∈ effectiveSublattice L M ↔ Even (a + b) := by
  rw [effectiveSublattice, AddSubgroup.mem_closure_pair]
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, zsmul_eq_mul, mul_one, mul_neg]
  constructor
  · rintro ⟨m, n, h1, h2⟩
    have e1 := congrArg (ZMod.castHom (even_iff_two_dvd.mp hL) (ZMod 2)) h1
    have e2 := congrArg (ZMod.castHom (even_iff_two_dvd.mp hM) (ZMod 2)) h2
    rw [map_add, map_intCast, map_intCast, map_intCast] at e1
    rw [map_add, map_neg, map_intCast, map_intCast, map_intCast] at e2
    have two : (2 : ZMod 2) = 0 := rfl
    have e : ((a + b : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_add, ← e1, ← e2]
      linear_combination (n : ZMod 2) * two
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    exact even_iff_two_dvd.mpr (by exact_mod_cast e)
  · rintro ⟨k, hk⟩
    refine ⟨k - b, k, ?_, ?_⟩
    · rw [show (a : ZMod L) = ((k - b + k : ℤ) : ZMod L) from congrArg _ (by omega)]
      push_cast
      ring
    · push_cast
      ring

theorem effectiveSublattice_index_eq_two_iff (L M : ℕ) :
    (effectiveSublattice L M).index = 2 ↔ Even L ∧ Even M := by
  constructor
  · intro h
    by_contra hne
    have htop : effectiveSublattice L M = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
      rw [effectiveSublattice, AddSubgroup.mem_closure_pair]
      simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, zsmul_eq_mul, mul_one, mul_neg]
      rcases not_and_or.mp hne with hL | hM
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hL
        refine ⟨(k + 1) * (x - y), (k + 1) * (x - y) + y, ?_, ?_⟩
        · rw [show (x : ZMod L) = ((((k + 1) * (x - y) + ((k + 1) * (x - y) + y)
            - (x - y) * L : ℤ)) : ZMod L) from congrArg _ (by rw [hk]; push_cast; ring)]
          push_cast
          rw [ZMod.natCast_self]
          ring
        · push_cast
          ring
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hM
        refine ⟨(k + 1) * (x - y), x - (k + 1) * (x - y), ?_, ?_⟩
        · push_cast
          ring
        · rw [show (y : ZMod M) = (((-((k + 1) * (x - y)) + (x - (k + 1) * (x - y))
            + (x - y) * M : ℤ)) : ZMod M) from congrArg _ (by rw [hk]; push_cast; ring)]
          push_cast
          rw [ZMod.natCast_self]
          ring
    rw [htop, AddSubgroup.index_top] at h
    exact absurd h (by norm_num)
  · rintro ⟨hL, hM⟩
    rw [AddSubgroup.index_eq_two_iff]
    refine ⟨(((1 : ℤ) : ZMod L), ((0 : ℤ) : ZMod M)), ?_⟩
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
    rw [show (((x : ZMod L), (y : ZMod M)) + (((1 : ℤ) : ZMod L), ((0 : ℤ) : ZMod M)))
        = (((x + 1 : ℤ) : ZMod L), ((y + 0 : ℤ) : ZMod M)) by
          rw [Prod.mk_add_mk, Int.cast_add, Int.cast_add],
      mem_effectiveSublattice_iff_even_add hL hM, mem_effectiveSublattice_iff_even_add hL hM,
      show x + 1 + (y + 0) = x + y + 1 by ring, Int.even_add_one]
    rcases em (Even (x + y)) with h | h
    · exact Or.inr ⟨h, not_not.mpr h⟩
    · exact Or.inl ⟨h, h⟩

end HoneycombLattice
