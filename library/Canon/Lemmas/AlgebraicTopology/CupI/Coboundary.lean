import Canon.AlgebraicTopology.CochainCupI
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.CupI.SignedBoundary
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# The coboundary formula for Steenrod's cup-`i` products

For cochains `u`, `v` of degrees `p`, `q` with values in a commutative ring on a simplicial set,
with `d` the alternating sum over the faces,

`d (u ⌣ᵢ v) = d u ⌣ᵢ v + (-1)ᵖ u ⌣ᵢ d v + (-1)^(p+q-i) u ⌣ᵢ₋₁ v + (-1)^(pq+p+q) v ⌣ᵢ₋₁ u`,

the last two terms being absent for `i = 0` (`cochainCupI_succ_coboundary_signed`,
`cochainCupI_zero_coboundary_signed`).  Modulo 2 the signs disappear
(`cochainCupI_succ_coboundary`, `cochainCupI_zero_coboundary`).  The proof evaluates the boundary
formula for the Steenrod diagonals (`AlgebraicTopology.CupI.signedSum_boundary`) on the products
of the values of `u` and `v` on the faces of a simplex.
-/

universe u v

open CategoryTheory Simplicial Opposite Finset

namespace AlgebraicTopology

variable {S : SSet.{u}} {A : Type v} [CommRing A]

/-- The cup-`i` product as a signed sum over the `i`-th Steenrod diagonal of the simplex. -/
theorem cochainCupI_eq_signedSum (i p q n : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A)
    (σ : S _⦋n⦌) :
    cochainCupI i p q n u v σ =
      CupI.signedSum (i + 1) (fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
        (univ : Finset (Fin (n + 1))) :=
  rfl

/-- Modulo 2 the cup-`i` product is the plain sum over the `i`-th Steenrod diagonal. -/
theorem cochainCupI_apply (i p q n : ℕ) (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n⦌) :
    cochainCupI i p q n u v σ =
      CupI.diagSum (i + 1) (fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
        (univ : Finset (Fin (n + 1))) := by
  simp only [cochainCupI, LinearMap.mk₂_apply, CharTwo.neg_eq, one_pow, one_mul]
  rfl

/-- A face of the face of `σ` spanned by `L` is the face of `σ` spanned by `L` without one
vertex. -/
theorem δ_simplexFaceOn {n p : ℕ} (L : Finset (Fin (n + 1))) (h : L.card = p + 2)
    (j : Fin (p + 2)) (σ : S _⦋n⦌) :
    S.δ j (simplexFaceOn S L h σ) =
      simplexFaceOn S (L.erase (L.orderEmbOfFin h j))
        (by rw [card_erase_of_mem (orderEmbOfFin_mem L h j), h]; rfl) σ := by
  unfold simplexFaceOn
  simp only [SimplicialObject.δ, sset_map_map]
  congr 4
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  have key := orderEmbOfFin_unique (s := L.erase (L.orderEmbOfFin h j))
    (by rw [card_erase_of_mem (orderEmbOfFin_mem L h j), h]; rfl : _ = p + 1)
    (f := fun i => L.orderEmbOfFin h (j.succAbove i))
    (fun i => mem_erase.2 ⟨fun heq => Fin.succAbove_ne j i ((L.orderEmbOfFin h).injective heq),
      orderEmbOfFin_mem L h _⟩)
    ((L.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j))
  exact key

/-- The face of `σ` spanned by the image of `L` under the `x`-th coface map is the face of the
`x`-th face of `σ` spanned by `L`. -/
theorem simplexFaceOn_map_succAbove {n p : ℕ} (x : Fin (n + 2)) (L : Finset (Fin (n + 1)))
    (h : L.card = p + 1) (σ : S _⦋n + 1⦌) :
    simplexFaceOn S (L.map x.succAboveOrderEmb.toEmbedding) (by rw [card_map]; exact h) σ =
      simplexFaceOn S L h (S.δ x σ) := by
  unfold simplexFaceOn
  simp only [SimplicialObject.δ, sset_map_map]
  congr 4
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  have key := orderEmbOfFin_unique (s := L.map x.succAboveOrderEmb.toEmbedding)
    (by rw [card_map]; exact h : _ = p + 1)
    (f := fun i => x.succAbove (L.orderEmbOfFin h i))
    (fun i => mem_map_of_mem _ (orderEmbOfFin_mem L h i))
    ((Fin.strictMono_succAbove x).comp (L.orderEmbOfFin h).strictMono)
  exact key.symm

/-- The value of a cochain on a face of the `x`-th face of `σ`. -/
theorem cochainOnFace_map_succAbove {A : Type v} [Zero A] {n p : ℕ} (u : S _⦋p⦌ → A)
    (x : Fin (n + 2))
    (L : Finset (Fin (n + 1))) (σ : S _⦋n + 1⦌) :
    cochainOnFace u (L.map x.succAboveOrderEmb.toEmbedding) σ = cochainOnFace u L (S.δ x σ) := by
  unfold cochainOnFace
  by_cases h : L.card = p + 1
  · rw [dif_pos h, dif_pos (by rw [card_map]; exact h), simplexFaceOn_map_succAbove]
  · rw [dif_neg h, dif_neg (by rw [card_map]; exact h)]

/-- The number of elements of `L` before its `j`-th element is `j`. -/
theorem card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (L : Finset α) {k : ℕ}
    (h : L.card = k) (j : Fin k) : (L.filter (· < L.orderEmbOfFin h j)).card = j := by
  conv_lhs => enter [1, 2]; rw [← map_orderEmbOfFin_univ L h]
  rw [filter_map, card_map]
  simp [filter_gt_eq_Iio]

/-- The value of the coboundary of `u` on the face spanned by `L` is the alternating sum of the
values of `u` on the faces spanned by `L` without one vertex. -/
theorem cochainOnFace_coboundary {n p : ℕ} (u : S _⦋p⦌ → A) (L : Finset (Fin (n + 1)))
    (σ : S _⦋n⦌) :
    cochainOnFace (fun τ : S _⦋p + 1⦌ => ∑ j : Fin (p + 2), (-1) ^ (j : ℕ) * u (S.δ j τ)) L σ =
      ∑ x ∈ L, (-1) ^ (L.filter (· < x)).card * cochainOnFace u (L.erase x) σ := by
  unfold cochainOnFace
  split_ifs with h
  · have hmap : map (L.orderEmbOfFin h).toEmbedding univ = L := map_orderEmbOfFin_univ L h
    conv_rhs => arg 1; rw [← hmap]
    rw [sum_map]
    refine sum_congr rfl fun j _ => ?_
    have hc : (L.erase (L.orderEmbOfFin h j)).card = p + 1 := by
      rw [card_erase_of_mem (orderEmbOfFin_mem L h j), h]; rfl
    rw [RelEmbedding.coe_toEmbedding, card_filter_lt_orderEmbOfFin, dif_pos hc, δ_simplexFaceOn]
  · refine (sum_eq_zero fun x hx => ?_).symm
    rw [dif_neg, mul_zero]
    rw [card_erase_of_mem hx]
    have := card_pos.2 ⟨x, hx⟩
    omega

/-- The cup-`i` product on the `x`-th face of `σ`, as a sum over the diagonal of the vertex set
of `σ` without `x`. -/
theorem cochainCupI_δ (i p q n : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A)
    (x : Fin (n + 2)) (σ : S _⦋n + 1⦌) :
    cochainCupI i p q n u v (S.δ x σ) =
      CupI.signedSum (i + 1) (fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
        ((univ : Finset (Fin (n + 2))).erase x) := by
  have hmap : (univ : Finset (Fin (n + 1))).map x.succAboveOrderEmb.toEmbedding =
      (univ : Finset (Fin (n + 2))).erase x := by
    ext y
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true, RelEmbedding.coe_toEmbedding,
      Fin.succAboveOrderEmb_apply]
    constructor
    · rintro ⟨z, rfl⟩
      exact Fin.succAbove_ne x z
    · intro hy
      exact Fin.exists_succAbove_eq hy
  rw [← hmap, CupI.signedSum_map, cochainCupI_eq_signedSum]
  refine CupI.signedSum_congr fun L _ R _ _ => ?_
  rw [cochainOnFace_map_succAbove, cochainOnFace_map_succAbove]

/-- A power of `-1` in the number of vertices of a face depends only on the degree of a cochain
that does not vanish on it. -/
theorem neg_one_pow_card_mul_cochainOnFace {n p : ℕ} (u : S _⦋p⦌ → A) (f : ℕ → ℕ)
    (L : Finset (Fin (n + 1))) (σ : S _⦋n⦌) :
    (-1 : A) ^ f L.card * cochainOnFace u L σ = (-1) ^ f (p + 1) * cochainOnFace u L σ := by
  by_cases h : L.card = p + 1
  · rw [h]
  · unfold cochainOnFace
    rw [dif_neg h, mul_zero, mul_zero]

/-- The boundary of the function `(L, R) ↦ u(σ|L) v(σ|R)` of two faces is given by the
coboundaries of `u` and of `v`. -/
theorem signedFaceBoundary_cochainOnFace {n p q : ℕ} (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A)
    (σ : S _⦋n⦌) (L R : Finset (Fin (n + 1))) :
    CupI.signedFaceBoundary (fun L R => cochainOnFace u L σ * cochainOnFace v R σ) L R =
      cochainOnFace (fun τ : S _⦋p + 1⦌ => ∑ j : Fin (p + 2), (-1) ^ (j : ℕ) * u (S.δ j τ)) L σ *
          cochainOnFace v R σ +
        (-1) ^ p * (cochainOnFace u L σ *
          cochainOnFace (fun τ : S _⦋q + 1⦌ =>
            ∑ j : Fin (q + 2), (-1) ^ (j : ℕ) * v (S.δ j τ)) R σ) := by
  unfold CupI.signedFaceBoundary
  rw [cochainOnFace_coboundary, cochainOnFace_coboundary]
  have h := neg_one_pow_card_mul_cochainOnFace (A := A) u (· + 1) L σ
  have e : (-1 : A) ^ (p + 1 + 1) = (-1) ^ p := by rw [pow_add, pow_add]; ring
  beta_reduce at h
  rw [e] at h
  simp only [← mul_assoc]
  rw [← h]
  simp only [sum_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  ring

/-- The identity behind the coboundary formulas, for `i + 1` cut vertices. -/
theorem sum_cochainCupI_δ (i p q n : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A) (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1) ^ (j : ℕ) * cochainCupI i p q n u v (S.δ j σ) =
      cochainCupI i (p + 1) q (n + 1)
          (fun τ => ∑ j : Fin (p + 2), (-1) ^ (j : ℕ) * u (S.δ j τ)) v σ +
        (-1) ^ p * cochainCupI i p (q + 1) (n + 1) u
          (fun τ => ∑ j : Fin (q + 2), (-1) ^ (j : ℕ) * v (S.δ j τ)) σ +
        (-1) ^ n *
          (CupI.signedSum i (fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
              (univ : Finset (Fin (n + 2))) +
            (-1) ^ i * CupI.signedSum i
              (CupI.swapFaces fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
              (univ : Finset (Fin (n + 2)))) := by
  have key := CupI.signedSum_boundary i
    (fun L R => cochainOnFace u L σ * cochainOnFace v R σ) (univ : Finset (Fin (n + 2)))
  have hl : ∀ x : Fin (n + 2), ((univ : Finset (Fin (n + 2))).filter (· < x)).card = x := by
    intro x
    rw [filter_gt_eq_Iio, Fin.card_Iio]
  have hs : (-1 : A) ^ (univ : Finset (Fin (n + 2))).card = (-1) ^ n := by
    rw [card_univ, Fintype.card_fin, pow_add]
    ring
  rw [hs, CupI.signedSum_congr fun L _ R _ _ => signedFaceBoundary_cochainOnFace u v σ L R,
    CupI.signedSum_add, CupI.signedSum_mul, ← cochainCupI_eq_signedSum,
    ← cochainCupI_eq_signedSum] at key
  rw [← key]
  exact sum_congr rfl fun x _ => by rw [hl, cochainCupI_δ]

/-- **The coboundary formula for the cup-`0` product**:
`d (u ⌣₀ v) = d u ⌣₀ v + (-1)ᵖ u ⌣₀ d v`. -/
theorem cochainCupI_zero_coboundary_signed (p q n : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A)
    (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1) ^ (j : ℕ) * cochainCupI 0 p q n u v (S.δ j σ) =
      cochainCupI 0 (p + 1) q (n + 1)
          (fun τ => ∑ j : Fin (p + 2), (-1) ^ (j : ℕ) * u (S.δ j τ)) v σ +
        (-1) ^ p * cochainCupI 0 p (q + 1) (n + 1) u
          (fun τ => ∑ j : Fin (q + 2), (-1) ^ (j : ℕ) * v (S.δ j τ)) σ := by
  rw [sum_cochainCupI_δ, CupI.signedSum_zero, CupI.signedSum_zero]
  unfold CupI.swapFaces
  have h : ∀ {r : ℕ} (w : S _⦋r⦌ → A), cochainOnFace w (∅ : Finset (Fin (n + 2))) σ = 0 :=
    fun w => by unfold cochainOnFace; rw [dif_neg (by simp)]
  beta_reduce
  rw [h u, h v]
  simp

/-- **The coboundary formula for the cup-`(i + 1)` product**, in degree `n = p + q - (i + 1)`:
`d (u ⌣ᵢ₊₁ v) = d u ⌣ᵢ₊₁ v + (-1)ᵖ u ⌣ᵢ₊₁ d v + (-1)ⁿ u ⌣ᵢ v + (-1)^(pq+p+q) v ⌣ᵢ u`. -/
theorem cochainCupI_succ_coboundary_signed (i p q n : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A)
    (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), (-1) ^ (j : ℕ) * cochainCupI (i + 1) p q n u v (S.δ j σ) =
      cochainCupI (i + 1) (p + 1) q (n + 1)
          (fun τ => ∑ j : Fin (p + 2), (-1) ^ (j : ℕ) * u (S.δ j τ)) v σ +
        (-1) ^ p * cochainCupI (i + 1) p (q + 1) (n + 1) u
          (fun τ => ∑ j : Fin (q + 2), (-1) ^ (j : ℕ) * v (S.δ j τ)) σ +
        (-1) ^ n * cochainCupI i p q (n + 1) u v σ +
        (-1) ^ (p * q + p + q) * cochainCupI i q p (n + 1) v u σ := by
  have hswap : (-1 : A) ^ n * ((-1) ^ (i + 1) * CupI.signedSum (i + 1)
      (CupI.swapFaces fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
        (univ : Finset (Fin (n + 2)))) =
      (-1) ^ (p * q + p + q) * cochainCupI i q p (n + 1) v u σ := by
    rw [cochainCupI_eq_signedSum, ← CupI.signedSum_mul, ← CupI.signedSum_mul,
      ← CupI.signedSum_mul]
    refine CupI.signedSum_congr fun L _ R _ hLR => ?_
    rw [card_univ, Fintype.card_fin] at hLR
    unfold CupI.swapFaces cochainOnFace
    beta_reduce
    by_cases hL : L.card = q + 1
    · by_cases hR : R.card = p + 1
      · have hn : n + i + 1 = p + q := by omega
        rw [dif_pos hL, dif_pos hR, hL, hR]
        have e : (-1 : A) ^ n * (-1) ^ (i + 1) * (-1) ^ ((q + 1 + 1) * (p + 1 + 1)) =
            (-1) ^ (p * q + p + q) := by
          rw [← pow_add, ← pow_add, show n + (i + 1) + (q + 1 + 1) * (p + 1 + 1) =
            p * q + p + q + ((p + q + 2) + (p + q + 2)) by
              rw [show n + (i + 1) = p + q by omega]; ring, pow_add,
            Even.neg_one_pow ⟨_, rfl⟩, mul_one]
        rw [← e]
        ring
      · simp [dif_neg hR]
    · simp [dif_neg hL]
  rw [sum_cochainCupI_δ, ← hswap, ← cochainCupI_eq_signedSum]
  ring

/-- **The coboundary formula for the cup product modulo 2** (the cup-`0` product):
`d (u ⌣₀ v) = d u ⌣₀ v + u ⌣₀ d v`. -/
theorem cochainCupI_zero_coboundary (p q n : ℕ) (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), cochainCupI 0 p q n u v (S.δ j σ) =
      cochainCupI 0 (p + 1) q (n + 1) (fun τ => ∑ j : Fin (p + 2), u (S.δ j τ)) v σ +
        cochainCupI 0 p (q + 1) (n + 1) u (fun τ => ∑ j : Fin (q + 2), v (S.δ j τ)) σ := by
  simpa [CharTwo.neg_eq] using cochainCupI_zero_coboundary_signed p q n u v σ

/-- **The coboundary formula for the cup-`(i + 1)` product modulo 2**:
`d (u ⌣ᵢ₊₁ v) = d u ⌣ᵢ₊₁ v + u ⌣ᵢ₊₁ d v + u ⌣ᵢ v + v ⌣ᵢ u`. -/
theorem cochainCupI_succ_coboundary (i p q n : ℕ) (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), cochainCupI (i + 1) p q n u v (S.δ j σ) =
      cochainCupI (i + 1) (p + 1) q (n + 1) (fun τ => ∑ j : Fin (p + 2), u (S.δ j τ)) v σ +
        cochainCupI (i + 1) p (q + 1) (n + 1) u (fun τ => ∑ j : Fin (q + 2), v (S.δ j τ)) σ +
        cochainCupI i p q (n + 1) u v σ + cochainCupI i q p (n + 1) v u σ := by
  simpa [CharTwo.neg_eq] using cochainCupI_succ_coboundary_signed i p q n u v σ

/-- The cup-`i` products commute with a change of the coefficient ring. -/
theorem cochainCupI_map_ringHom {B : Type*} [CommRing B] (φ : A →+* B) (i p q n : ℕ)
    (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A) (σ : S _⦋n⦌) :
    φ (cochainCupI i p q n u v σ) = cochainCupI i p q n (φ ∘ u) (φ ∘ v) σ := by
  rw [cochainCupI_eq_signedSum, cochainCupI_eq_signedSum]
  unfold CupI.signedSum
  rw [map_sum]
  refine sum_congr rfl fun J _ => ?_
  unfold cochainOnFace
  beta_reduce
  split_ifs <;> simp

end AlgebraicTopology
