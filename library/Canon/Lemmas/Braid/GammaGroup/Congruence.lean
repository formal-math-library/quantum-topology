import Canon.Lemmas.Braid.ClosedBraid.BlockCrossingSum
import Canon.Lemmas.Braid.GammaGroup.ClosureRel
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.Knot.ConnectedSumUnique

/-!
# The relation `R_n` and crossings of two blocks

For words `w₁` on `k + 1` strands and `w₂` on `l + 1` strands, the crossing of the two blocks is
the word on `k + 1 + (l + 1)` strands that performs `w₁` on the first `k + 1` strands, `w₂` on
the last `l + 1` strands, and then crosses the strands `k` and `k + 1`; its closure is a
connected sum of the closures of `w₁` and `w₂`.

* `Braid.mk_blockCrossing`: the braid of the crossing of two blocks.
* `Braid.exists_isClosure_blockCrossing`: the crossing of two blocks whose closures are knots
  has a knot as its closure.
* `Braid.ClosureGammaRel.of_isClosure_blockCrossing`: if the braids of two pairs of blocks
  differ by elements of the term `γ_n` of the lower central series of the pure braid groups, the
  closures of the crossings of the blocks are related by `R_n`.
* `Braid.ClosureGammaRel.isConnectedSum`: the relation `R_n` is a congruence for the connected
  sum.
-/

open scoped Manifold

namespace Braid

/-- The braid of the crossing of two blocks: the two braids side by side, followed by the
generator `σ_k` that crosses the last strand of the first with the first strand of the second,
or by its inverse. -/
theorem mk_blockCrossing {k l : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool))
    (w₂ : List (Fin (l + 1 - 1) × Bool)) (b : Bool) :
    BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk
      (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
        [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)])) =
      BraidGroup.shiftHom 0 (by omega) (BraidGroup.mk (k + 1) (FreeGroup.mk w₁)) *
        BraidGroup.shiftHom (k + 1) (by omega) (BraidGroup.mk (l + 1) (FreeGroup.mk w₂)) *
          BraidGroup.σNat (k + 1 + (l + 1)) k ^ (if b then (1 : ℤ) else -1) := by
  have e : BraidGroup.mk (k + 1 + (l + 1))
      (FreeGroup.mk [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)]) =
      BraidGroup.σNat (k + 1 + (l + 1)) k ^ (if b then (1 : ℤ) else -1) := by
    rw [BraidGroup.σNat_of_lt (by omega), ← BraidGroup.mk_of, ← map_zpow]
    cases b
    · rw [if_neg (by simp), zpow_neg_one]
      rfl
    · rw [if_pos rfl, zpow_one]
      rfl
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, mk_map_shiftLetter,
    mk_map_shiftLetter, e]

/-- **Crossings of related blocks are related.**  If the braids of the words `v₁` and `v₂`
are the braids of the words `w₁` and `w₂` multiplied by elements of the term `γ_n` of the lower
central series of the pure braid groups, then every closure of the crossing of the blocks `w₁`
and `w₂` is related by `R_n` to every closure of the crossing of the blocks `v₁` and `v₂`. -/
theorem ClosureGammaRel.of_isClosure_blockCrossing (n : ℕ) {k l : ℕ}
    {w₁ v₁ : List (Fin (k + 1 - 1) × Bool)} {w₂ v₂ : List (Fin (l + 1 - 1) × Bool)} (b : Bool)
    {p₁ : BraidGroup (k + 1)} {p₂ : BraidGroup (l + 1)}
    (hp₁ : p₁ ∈ (PureBraidGroup (k + 1)).lowerCentralSeries (n - 1))
    (hp₂ : p₂ ∈ (PureBraidGroup (l + 1)).lowerCentralSeries (n - 1))
    (hv₁ : BraidGroup.mk (k + 1) (FreeGroup.mk v₁) =
      p₁ * BraidGroup.mk (k + 1) (FreeGroup.mk w₁))
    (hv₂ : BraidGroup.mk (l + 1) (FreeGroup.mk v₂) =
      p₂ * BraidGroup.mk (l + 1) (FreeGroup.mk w₂))
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsClosure (BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk
      (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
        [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)]))) K)
    (hK' : IsClosure (BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk
      (v₁.map (shiftLetter 0 (by omega)) ++ v₂.map (shiftLetter (k + 1) (by omega)) ++
        [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)]))) K') :
    ClosureGammaRel n K K' := by
  refine ⟨k + 1 + (l + 1), _, BraidGroup.shiftHom 0 (by omega) p₁ *
    BraidGroup.shiftHom (k + 1) (by omega) p₂,
    mul_mem (shiftHom_mem_lowerCentralSeries 0 (by omega) hp₁)
      (shiftHom_mem_lowerCentralSeries (k + 1) (by omega) hp₂), hK, ?_⟩
  have e : BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk
      (v₁.map (shiftLetter 0 (by omega)) ++ v₂.map (shiftLetter (k + 1) (by omega)) ++
        [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)])) =
      BraidGroup.shiftHom 0 (by omega) p₁ * BraidGroup.shiftHom (k + 1) (by omega) p₂ *
        BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk
          (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
            [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), b)])) := by
    rw [mk_blockCrossing, mk_blockCrossing, hv₁, hv₂, map_mul, map_mul]
    have hc := commute_shiftHom (s := 0) (t := k + 1) (N := k + 1 + (l + 1)) (by omega)
      (by omega) (by omega) (BraidGroup.mk (k + 1) (FreeGroup.mk w₁)) p₂
    simp only [mul_assoc]
    rw [← mul_assoc (BraidGroup.shiftHom 0 _ (BraidGroup.mk (k + 1) (FreeGroup.mk w₁))),
      hc.eq, mul_assoc]
  rw [← e]
  exact hK'

/-- The crossing of two blocks whose closures are knots has a knot as its closure: its
permutation is one cycle. -/
theorem exists_isClosure_blockCrossing {k l : ℕ} {w₁ : List (Fin (k + 1 - 1) × Bool)}
    {w₂ : List (Fin (l + 1 - 1) × Bool)}
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : IsClosure (BraidGroup.mk (k + 1) (FreeGroup.mk w₁)) K₁)
    (h₂ : IsClosure (BraidGroup.mk (l + 1) (FreeGroup.mk w₂)) K₂) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure (BraidGroup.mk (k + 1 + (l + 1)) (FreeGroup.mk
        (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter (k + 1) (by omega)) ++
          [((⟨k, by omega⟩ : Fin (k + 1 + (l + 1) - 1)), true)]))) K := by
  rw [mk_blockCrossing, if_pos rfl, zpow_one]
  exact exists_isClosure_of_sameCycle (by omega) (sameCycle_toPerm_block (by omega) (by omega)
    h₁.sameCycle_toPerm h₂.sameCycle_toPerm)

/-- **`R_n` is a congruence for the connected sum**: connected sums of knots that are related
by `R_n` are related by `R_n`.  The knots are closures of braids `b₁`, `b₂` and `p₁ * b₁`,
`p₂ * b₂`; the crossings of these pairs of blocks close to connected sums and differ by the
element `p₁ ⊗ p₂` of the same term of the lower central series. -/
theorem ClosureGammaRel.isConnectedSum (n : ℕ)
    {K₁ K₂ K K₁' K₂' K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : ClosureGammaRel n K₁ K₁') (h₂ : ClosureGammaRel n K₂ K₂')
    (h : Knot.IsConnectedSum K₁ K₂ K) (h' : Knot.IsConnectedSum K₁' K₂' K') :
    ClosureGammaRel n K K' := by
  have hword : ∀ {N : ℕ} (β : BraidGroup N),
      ∃ w : List (Fin (N - 1) × Bool), BraidGroup.mk N (FreeGroup.mk w) = β := by
    intro N β
    obtain ⟨y, rfl⟩ := BraidGroup.mk_surjective N β
    obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = y := Quot.exists_rep y
    exact ⟨w, rfl⟩
  obtain ⟨N₁, b₁, p₁, hp₁, hb₁, hpb₁⟩ := h₁
  obtain ⟨N₂, b₂, p₂, hp₂, hb₂, hpb₂⟩ := h₂
  obtain ⟨k, rfl⟩ : ∃ k, N₁ = k + 1 := ⟨N₁ - 1, by have := hb₁.one_le; omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, N₂ = l + 1 := ⟨N₂ - 1, by have := hb₂.one_le; omega⟩
  obtain ⟨w₁, rfl⟩ := hword b₁
  obtain ⟨w₂, rfl⟩ := hword b₂
  obtain ⟨v₁, hv₁⟩ := hword (p₁ * BraidGroup.mk (k + 1) (FreeGroup.mk w₁))
  obtain ⟨v₂, hv₂⟩ := hword (p₂ * BraidGroup.mk (l + 1) (FreeGroup.mk w₂))
  rw [← hv₁] at hpb₁
  rw [← hv₂] at hpb₂
  -- knots that close the crossings of the blocks: they are connected sums of the given knots
  obtain ⟨K₀, hK₀⟩ := exists_isClosure_blockCrossing hb₁ hb₂
  obtain ⟨K₀', hK₀'⟩ := exists_isClosure_blockCrossing hpb₁ hpb₂
  have s := isConnectedSum_of_isClosure_blockCrossing w₁ w₂ true hb₁ hb₂ hK₀
  have s' := isConnectedSum_of_isClosure_blockCrossing v₁ v₂ true hpb₁ hpb₂ hK₀'
  exact ClosureGammaRel.of_isClosure_blockCrossing n true hp₁ hp₂ hv₁ hv₂
    (hK₀.of_isotopic (s.isotopic h)) (hK₀'.of_isotopic (s'.isotopic h'))

end Braid
