import Canon.Lemmas.AlgebraicTopology.CupI.Values

/-!
# Steenrod's cup-`i` products in low degrees

Closed formulas, in terms of the faces `δ j σ` of a simplex `σ`, for the cup-`i` products
`AlgebraicTopology.cochainCupI` of cochains modulo 2 of degrees at most three.  With the vertices
of `σ` written `0, 1, …, n` and a face written by its vertices:

* `(u ⌣₀ v)(012) = u(01) v(12)` for `1`-cochains;
* `(u ⌣₁ v)(012) = u(012) (v(01) + v(12))` for a `2`-cochain `u` and a `1`-cochain `v`;
* `(u ⌣₁ v)(012) = u(02) v(012)` for a `1`-cochain `u` and a `2`-cochain `v`;
* `(u ⌣₁ v)(0123) = u(023) v(012) + u(013) v(123)` for `2`-cochains;
* `(u ⌣₂ v)(01234) = u(0123) v(0134) + u(0234) v(0124) + u(0123) v(1234) + u(0134) v(1234)` for
  `3`-cochains;
* `(u ⌣₀ v)(01234) = u(012) v(234)` for `2`-cochains;
* `(u ⌣₀ v)(0123) = u(01) v(123)` for a `1`-cochain `u` and a `2`-cochain `v`;
* `(u ⌣₁ v)(012345) = u(0345) v(0123) + u(0145) v(1234) + u(0125) v(2345)` for `3`-cochains.
-/

universe u

open CategoryTheory Simplicial Opposite Finset

namespace AlgebraicTopology

variable {S : SSet.{u}}

/-- The value of a cochain on the face of a simplex spanned by all vertices but the `j`-th is
its value on the `j`-th face. -/
theorem cochainOnFace_erase {n : ℕ} (u : S _⦋n⦌ → ZMod 2) (j : Fin (n + 2)) (σ : S _⦋n + 1⦌) :
    cochainOnFace u ((univ : Finset (Fin (n + 2))).erase j) σ = u (S.δ j σ) := by
  have hmap : (univ : Finset (Fin (n + 1))).map j.succAboveOrderEmb.toEmbedding =
      (univ : Finset (Fin (n + 2))).erase j := by
    ext y
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true, RelEmbedding.coe_toEmbedding,
      Fin.succAboveOrderEmb_apply]
    constructor
    · rintro ⟨z, rfl⟩
      exact Fin.succAbove_ne j z
    · intro hy
      exact Fin.exists_succAbove_eq hy
  rw [← hmap, cochainOnFace_map_succAbove, cochainOnFace_univ]

/-- The cup-`0` product of two `1`-cochains on a `2`-simplex `σ = (012)` is
`u(01) v(12)`. -/
theorem cochainCupI_zero_one_one (u v : S _⦋1⦌ → ZMod 2) (σ : S _⦋2⦌) :
    cochainCupI 0 1 1 2 u v σ = u (S.δ 2 σ) * v (S.δ 0 σ) := by
  have h : (univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  have h0 : (cupIFront univ ({0} : Finset (Fin 3))).card ≠ 1 + 1 := by decide
  have h1 : cupIFront univ ({1} : Finset (Fin 3)) = univ.erase 2 := by decide
  have h1' : cupIBack univ ({1} : Finset (Fin 3)) = univ.erase 0 := by decide
  have h2 : (cupIFront univ ({2} : Finset (Fin 3))).card ≠ 1 + 1 := by decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 3)).powersetCard 1,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h1',
    cochainOnFace_erase, cochainOnFace_erase]
  have e0 : cochainOnFace u (cupIFront univ ({0} : Finset (Fin 3))) σ = 0 := dif_neg h0
  have e2 : cochainOnFace u (cupIFront univ ({2} : Finset (Fin 3))) σ = 0 := dif_neg h2
  rw [e0, e2]
  ring

/-- The cup-`1` product of a `2`-cochain `u` and a `1`-cochain `v` on a `2`-simplex
`σ = (012)` is `u(012) (v(01) + v(12))`. -/
theorem cochainCupI_one_two_one (u : S _⦋2⦌ → ZMod 2) (v : S _⦋1⦌ → ZMod 2) (σ : S _⦋2⦌) :
    cochainCupI 1 2 1 2 u v σ = u σ * (v (S.δ 2 σ) + v (S.δ 0 σ)) := by
  have h : (univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have h1 : cupIFront univ ({0, 1} : Finset (Fin 3)) = univ := by decide
  have h1' : cupIBack univ ({0, 1} : Finset (Fin 3)) = univ.erase 2 := by decide
  have h2 : (cupIFront univ ({0, 2} : Finset (Fin 3))).card ≠ 2 + 1 := by decide
  have h3 : cupIFront univ ({1, 2} : Finset (Fin 3)) = univ := by decide
  have h3' : cupIBack univ ({1, 2} : Finset (Fin 3)) = univ.erase 0 := by decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 3)).powersetCard 2,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h1', h3, h3',
    cochainOnFace_univ, cochainOnFace_erase, cochainOnFace_erase]
  have e2 : cochainOnFace u (cupIFront univ ({0, 2} : Finset (Fin 3))) σ = 0 := dif_neg h2
  rw [e2]
  ring

/-- The cup-`1` product of a `1`-cochain `u` and a `2`-cochain `v` on a `2`-simplex
`σ = (012)` is `u(02) v(012)`. -/
theorem cochainCupI_one_one_two (u : S _⦋1⦌ → ZMod 2) (v : S _⦋2⦌ → ZMod 2) (σ : S _⦋2⦌) :
    cochainCupI 1 1 2 2 u v σ = u (S.δ 1 σ) * v σ := by
  have h : (univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have h1 : (cupIFront univ ({0, 1} : Finset (Fin 3))).card ≠ 1 + 1 := by decide
  have h2 : cupIFront univ ({0, 2} : Finset (Fin 3)) = univ.erase 1 := by decide
  have h2' : cupIBack univ ({0, 2} : Finset (Fin 3)) = univ := by decide
  have h3 : (cupIFront univ ({1, 2} : Finset (Fin 3))).card ≠ 1 + 1 := by decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 3)).powersetCard 2,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, h2, h2',
    cochainOnFace_univ, cochainOnFace_erase]
  have e1 : cochainOnFace u (cupIFront univ ({0, 1} : Finset (Fin 3))) σ = 0 := dif_neg h1
  have e3 : cochainOnFace u (cupIFront univ ({1, 2} : Finset (Fin 3))) σ = 0 := dif_neg h3
  rw [e1, e3]
  ring

/-- A summand of the cup-`i` product vanishes when one of the two sets of vertices has the wrong
number of elements. -/
theorem cochainOnFace_mul_eq_zero {n p q : ℕ} (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2)
    (L R : Finset (Fin (n + 1))) (σ : S _⦋n⦌) (h : L.card ≠ p + 1 ∨ R.card ≠ q + 1) :
    cochainOnFace u L σ * cochainOnFace v R σ = 0 := by
  rcases h with h | h
  · rw [show cochainOnFace u L σ = 0 from dif_neg h, zero_mul]
  · rw [show cochainOnFace v R σ = 0 from dif_neg h, mul_zero]

/-- The cup-`1` product of two `2`-cochains on a `3`-simplex `σ = (0123)` is
`u(023) v(012) + u(013) v(123)`. -/
theorem cochainCupI_one_two_two (u v : S _⦋2⦌ → ZMod 2) (σ : S _⦋3⦌) :
    cochainCupI 1 2 2 3 u v σ = u (S.δ 1 σ) * v (S.δ 3 σ) + u (S.δ 2 σ) * v (S.δ 0 σ) := by
  have hsub : ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) ⊆ univ.powersetCard 2 := by decide
  have hzero : ∀ J ∈ (univ : Finset (Fin 4)).powersetCard 2,
      J ∉ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) →
        (cupIFront univ J).card ≠ 2 + 1 ∨ (cupIBack univ J).card ≠ 2 + 1 := by decide
  have h1 : cupIFront univ ({0, 2} : Finset (Fin 4)) = univ.erase 1 := by decide
  have h1' : cupIBack univ ({0, 2} : Finset (Fin 4)) = univ.erase 3 := by decide
  have h2 : cupIFront univ ({1, 3} : Finset (Fin 4)) = univ.erase 2 := by decide
  have h2' : cupIBack univ ({1, 3} : Finset (Fin 4)) = univ.erase 0 := by decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 4)).powersetCard 2,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [← sum_subset hsub fun J hJ hJ' => cochainOnFace_mul_eq_zero u v _ _ σ (hzero J hJ hJ'),
    sum_insert (by decide), sum_singleton, h1, h1', h2, h2']
  simp only [cochainOnFace_erase]

/-- The cup-`2` product of two `3`-cochains on a `4`-simplex `σ = (01234)` is
`u(0123) v(0134) + u(0234) v(0124) + u(0123) v(1234) + u(0134) v(1234)`. -/
theorem cochainCupI_two_three_three (u v : S _⦋3⦌ → ZMod 2) (σ : S _⦋4⦌) :
    cochainCupI 2 3 3 4 u v σ =
      u (S.δ 4 σ) * v (S.δ 2 σ) + u (S.δ 1 σ) * v (S.δ 3 σ) + u (S.δ 4 σ) * v (S.δ 0 σ) +
        u (S.δ 2 σ) * v (S.δ 0 σ) := by
  have hsub : ({{0, 1, 3}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4}} : Finset (Finset (Fin 5))) ⊆
      univ.powersetCard 3 := by decide
  have hzero : ∀ J ∈ (univ : Finset (Fin 5)).powersetCard 3,
      J ∉ ({{0, 1, 3}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4}} : Finset (Finset (Fin 5))) →
        (cupIFront univ J).card ≠ 3 + 1 ∨ (cupIBack univ J).card ≠ 3 + 1 := by decide
  have h1 : cupIFront univ ({0, 1, 3} : Finset (Fin 5)) = univ.erase 4 := by decide
  have h1' : cupIBack univ ({0, 1, 3} : Finset (Fin 5)) = univ.erase 2 := by decide
  have h2 : cupIFront univ ({0, 2, 4} : Finset (Fin 5)) = univ.erase 1 := by decide
  have h2' : cupIBack univ ({0, 2, 4} : Finset (Fin 5)) = univ.erase 3 := by decide
  have h3 : cupIFront univ ({1, 2, 3} : Finset (Fin 5)) = univ.erase 4 := by decide
  have h3' : cupIBack univ ({1, 2, 3} : Finset (Fin 5)) = univ.erase 0 := by decide
  have h4 : cupIFront univ ({1, 3, 4} : Finset (Fin 5)) = univ.erase 2 := by decide
  have h4' : cupIBack univ ({1, 3, 4} : Finset (Fin 5)) = univ.erase 0 := by decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 5)).powersetCard 3,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [← sum_subset hsub fun J hJ hJ' => cochainOnFace_mul_eq_zero u v _ _ σ (hzero J hJ hJ'),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    h1, h1', h2, h2', h3, h3', h4, h4']
  simp only [cochainOnFace_erase]
  ring

/-- The value of a cochain on the face of a simplex spanned by all vertices but two is its value
on a face of a face: the `j`-th face of the simplex, and then the `c`-th face of that. -/
theorem cochainOnFace_map_erase {n : ℕ} (u : S _⦋n⦌ → ZMod 2) (j : Fin (n + 3))
    (c : Fin (n + 2)) (σ : S _⦋n + 2⦌) :
    cochainOnFace u
        (((univ : Finset (Fin (n + 2))).erase c).map j.succAboveOrderEmb.toEmbedding) σ =
      u (S.δ c (S.δ j σ)) := by
  rw [cochainOnFace_map_succAbove, cochainOnFace_erase]

/-- The cup-`0` product of two `2`-cochains on a `4`-simplex `σ = (01234)` is
`u(012) v(234)`. -/
theorem cochainCupI_zero_two_two (u v : S _⦋2⦌ → ZMod 2) (σ : S _⦋4⦌) :
    cochainCupI 0 2 2 4 u v σ = u (S.δ 3 (S.δ 4 σ)) * v (S.δ 0 (S.δ 0 σ)) := by
  have hsub : ({{2}} : Finset (Finset (Fin 5))) ⊆ univ.powersetCard 1 := by decide
  have hzero : ∀ J ∈ (univ : Finset (Fin 5)).powersetCard 1,
      J ∉ ({{2}} : Finset (Finset (Fin 5))) →
        (cupIFront univ J).card ≠ 2 + 1 ∨ (cupIBack univ J).card ≠ 2 + 1 := by decide
  have h1 : cupIFront univ ({2} : Finset (Fin 5)) =
      ((univ : Finset (Fin 4)).erase 3).map (4 : Fin 5).succAboveOrderEmb.toEmbedding := by
    decide
  have h1' : cupIBack univ ({2} : Finset (Fin 5)) =
      ((univ : Finset (Fin 4)).erase 0).map (0 : Fin 5).succAboveOrderEmb.toEmbedding := by
    decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 5)).powersetCard 1,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [← sum_subset hsub fun J hJ hJ' => cochainOnFace_mul_eq_zero u v _ _ σ (hzero J hJ hJ'),
    sum_singleton, h1, h1', cochainOnFace_map_erase, cochainOnFace_map_erase]

/-- The cup-`0` product of a `1`-cochain and a `2`-cochain on a `3`-simplex `σ = (0123)` is
`u(01) v(123)`. -/
theorem cochainCupI_zero_one_two (u : S _⦋1⦌ → ZMod 2) (v : S _⦋2⦌ → ZMod 2) (σ : S _⦋3⦌) :
    cochainCupI 0 1 2 3 u v σ = u (S.δ 2 (S.δ 3 σ)) * v (S.δ 0 σ) := by
  have hsub : ({{1}} : Finset (Finset (Fin 4))) ⊆ univ.powersetCard 1 := by decide
  have hzero : ∀ J ∈ (univ : Finset (Fin 4)).powersetCard 1,
      J ∉ ({{1}} : Finset (Finset (Fin 4))) →
        (cupIFront univ J).card ≠ 1 + 1 ∨ (cupIBack univ J).card ≠ 2 + 1 := by decide
  have h1 : cupIFront univ ({1} : Finset (Fin 4)) =
      ((univ : Finset (Fin 3)).erase 2).map (3 : Fin 4).succAboveOrderEmb.toEmbedding := by
    decide
  have h1' : cupIBack univ ({1} : Finset (Fin 4)) = univ.erase 0 := by decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 4)).powersetCard 1,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [← sum_subset hsub fun J hJ hJ' => cochainOnFace_mul_eq_zero u v _ _ σ (hzero J hJ hJ'),
    sum_singleton, h1, h1', cochainOnFace_map_erase, cochainOnFace_erase]

/-- The cup-`1` product of two `3`-cochains on a `5`-simplex `σ = (012345)` is
`u(0345) v(0123) + u(0145) v(1234) + u(0125) v(2345)`. -/
theorem cochainCupI_one_three_three (u v : S _⦋3⦌ → ZMod 2) (σ : S _⦋5⦌) :
    cochainCupI 1 3 3 5 u v σ =
      u (S.δ 1 (S.δ 2 σ)) * v (S.δ 4 (S.δ 5 σ)) + u (S.δ 2 (S.δ 3 σ)) * v (S.δ 4 (S.δ 0 σ)) +
        u (S.δ 3 (S.δ 4 σ)) * v (S.δ 0 (S.δ 0 σ)) := by
  have hsub : ({{0, 3}, {1, 4}, {2, 5}} : Finset (Finset (Fin 6))) ⊆ univ.powersetCard 2 := by
    decide
  have hzero : ∀ J ∈ (univ : Finset (Fin 6)).powersetCard 2,
      J ∉ ({{0, 3}, {1, 4}, {2, 5}} : Finset (Finset (Fin 6))) →
        (cupIFront univ J).card ≠ 3 + 1 ∨ (cupIBack univ J).card ≠ 3 + 1 := by decide
  have h1 : cupIFront univ ({0, 3} : Finset (Fin 6)) =
      ((univ : Finset (Fin 5)).erase 1).map (2 : Fin 6).succAboveOrderEmb.toEmbedding := by
    decide
  have h1' : cupIBack univ ({0, 3} : Finset (Fin 6)) =
      ((univ : Finset (Fin 5)).erase 4).map (5 : Fin 6).succAboveOrderEmb.toEmbedding := by
    decide
  have h2 : cupIFront univ ({1, 4} : Finset (Fin 6)) =
      ((univ : Finset (Fin 5)).erase 2).map (3 : Fin 6).succAboveOrderEmb.toEmbedding := by
    decide
  have h2' : cupIBack univ ({1, 4} : Finset (Fin 6)) =
      ((univ : Finset (Fin 5)).erase 4).map (0 : Fin 6).succAboveOrderEmb.toEmbedding := by
    decide
  have h3 : cupIFront univ ({2, 5} : Finset (Fin 6)) =
      ((univ : Finset (Fin 5)).erase 3).map (4 : Fin 6).succAboveOrderEmb.toEmbedding := by
    decide
  have h3' : cupIBack univ ({2, 5} : Finset (Fin 6)) =
      ((univ : Finset (Fin 5)).erase 0).map (0 : Fin 6).succAboveOrderEmb.toEmbedding := by
    decide
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin 6)).powersetCard 2,
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [← sum_subset hsub fun J hJ hJ' => cochainOnFace_mul_eq_zero u v _ _ σ (hzero J hJ hJ'),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, h1, h1', h2, h2', h3, h3']
  simp only [cochainOnFace_map_erase]
  ring

end AlgebraicTopology
