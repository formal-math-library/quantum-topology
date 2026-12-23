/-
The Cartan formula for the cup-`k` squares modulo 2.
-/
import Canon.Lemmas.AlgebraicTopology.CupI.CartanHomotopy
import Canon.Lemmas.AlgebraicTopology.CupI.Singular

/-!
# The Cartan formula

For cocycles `a`, `b` modulo 2 of degrees `p` and `q` the cup-`k` square of the product `a b` is
cohomologous to the sum of the products `(a ⌣ᵢ a) (b ⌣ⱼ b)` with `i + j = k`.  The cochain that
shows this is the value of the Cartan homotopy
(`Canon.Lemmas.AlgebraicTopology.CupI.CartanHomotopy`) at the function
`(A, B, C, D) ↦ a(A) b(B) a(C) b(D)` of four faces of a simplex.

## Main definitions

* `AlgebraicTopology.cartanCochain k n a b`: the cochain whose coboundary is the Cartan formula.

## Main results

* `AlgebraicTopology.sum_cartanCochain_δ`: the formula on a simplicial set.
* `AlgebraicTopology.cartan_mem_relativeCoboundaries`: the formula for an absolute cocycle `a` and
  a relative cocycle `b` of a pair of spaces.
* `AlgebraicTopology.cartan_two_two`, `AlgebraicTopology.cartan_one_three`,
  `AlgebraicTopology.cartan_three_one`, `AlgebraicTopology.cartan_zero_four`,
  `AlgebraicTopology.cartan_four_zero`: the formula for `Sq²` in total degree four; if one of the
  degrees is `0`, the two sides are equal as cochains.
-/

universe u

open CategoryTheory Simplicial Opposite Finset

namespace AlgebraicTopology

section SimplicialSet

variable {S : SSet.{u}}

/-- The face spanned by `A` of the face of `σ` spanned by `L` is the face of `σ` spanned by the
image of `A`. -/
theorem simplexFaceOn_simplexFaceOn {n m p : ℕ} (L : Finset (Fin (n + 1))) (hL : L.card = m + 1)
    (A : Finset (Fin (m + 1))) (hA : A.card = p + 1) (σ : S _⦋n⦌) :
    simplexFaceOn S (A.map (L.orderEmbOfFin hL).toEmbedding) (by rw [card_map]; exact hA) σ =
      simplexFaceOn S A hA (simplexFaceOn S L hL σ) := by
  unfold simplexFaceOn
  rw [sset_map_map]
  congr 4
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  have key := orderEmbOfFin_unique (s := A.map (L.orderEmbOfFin hL).toEmbedding)
    (by rw [card_map]; exact hA : _ = p + 1)
    (f := fun i => L.orderEmbOfFin hL (A.orderEmbOfFin hA i))
    (fun i => mem_map_of_mem _ (orderEmbOfFin_mem A hA i))
    ((L.orderEmbOfFin hL).strictMono.comp (A.orderEmbOfFin hA).strictMono)
  exact key.symm

/-- The value of a cochain on a face of the face of `σ` spanned by `L`. -/
theorem cochainOnFace_map_orderEmbOfFin {n m p : ℕ} (u : S _⦋p⦌ → ZMod 2)
    (L : Finset (Fin (n + 1))) (hL : L.card = m + 1) (A : Finset (Fin (m + 1))) (σ : S _⦋n⦌) :
    cochainOnFace u (A.map (L.orderEmbOfFin hL).toEmbedding) σ =
      cochainOnFace u A (simplexFaceOn S L hL σ) := by
  unfold cochainOnFace
  by_cases h : A.card = p + 1
  · rw [dif_pos h, dif_pos (by rw [card_map]; exact h), simplexFaceOn_simplexFaceOn]
  · rw [dif_neg h, dif_neg (by rw [card_map]; exact h)]

/-- The zero cochain is zero on every face. -/
theorem cochainOnFace_zero {n p : ℕ} (L : Finset (Fin (n + 1))) (σ : S _⦋n⦌) :
    cochainOnFace (0 : S _⦋p⦌ → ZMod 2) L σ = 0 := by
  unfold cochainOnFace
  split_ifs <;> rfl

/-- The empty set of vertices spans no face. -/
theorem cochainOnFace_empty {n p : ℕ} (u : S _⦋p⦌ → ZMod 2) (σ : S _⦋n⦌) :
    cochainOnFace u ∅ σ = 0 := by
  rw [cochainOnFace, dif_neg (by simp)]

/-- The products of the values of a `p`-cochain and a `q`-cochain vanish on the pairs of faces that
do not have `p + q + 2` vertices together. -/
theorem cochainOnFace_mul_eq_zero_of_card_add_ne {n p q : ℕ} (u : S _⦋p⦌ → ZMod 2)
    (v : S _⦋q⦌ → ZMod 2) {A B : Finset (Fin (n + 1))} (h : A.card + B.card ≠ p + q + 2)
    (σ : S _⦋n⦌) :
    cochainOnFace u A σ * cochainOnFace v B σ = 0 := by
  by_cases hA : A.card = p + 1
  · rw [cochainOnFace, cochainOnFace, dif_neg (show B.card ≠ q + 1 by omega), mul_zero]
  · rw [cochainOnFace, dif_neg hA, zero_mul]

/-- The value of `u ⌣ᵢ v` on the face of `σ` spanned by `L`, as a sum over the Steenrod diagonal
of `L`.  For `i > p + q`, where the subtraction is truncated, both sides vanish. -/
theorem cochainOnFace_cochainCupI (i p q : ℕ) {n : ℕ} (u : S _⦋p⦌ → ZMod 2)
    (v : S _⦋q⦌ → ZMod 2) (L : Finset (Fin (n + 1))) (σ : S _⦋n⦌) :
    cochainOnFace (cochainCupI i p q (p + q - i) u v) L σ =
      CupI.diagSum (i + 1) (fun A B => cochainOnFace u A σ * cochainOnFace v B σ) L := by
  by_cases hL : L.card = p + q - i + 1
  · have hmap : univ.map (L.orderEmbOfFin hL).toEmbedding = L := map_orderEmbOfFin_univ L hL
    conv_rhs => rw [← hmap]
    rw [CupI.diagSum_map, cochainOnFace, dif_pos hL, cochainCupI_apply]
    simp only [cochainOnFace_map_orderEmbOfFin]
  · rw [cochainOnFace, dif_neg hL]
    rcases L.eq_empty_or_nonempty with rfl | hL'
    · exact (CupI.diagSum_of_card_lt (by simp) _).symm
    · have := card_pos.2 hL'
      exact (CupI.diagSum_eq_zero fun A B hAB =>
        cochainOnFace_mul_eq_zero_of_card_add_ne u v (by omega) σ).symm

/-- The function `(A, B, C, D) ↦ a(A) b(B) a(C) b(D)` of four faces of a simplex `σ`. -/
def crossFaces {n p q : ℕ} (a : S _⦋p⦌ → ZMod 2) (b : S _⦋q⦌ → ZMod 2) (σ : S _⦋n⦌) :
    CupI.FourFaces (Fin (n + 1)) := fun A B C D =>
  cochainOnFace a A σ * cochainOnFace b B σ * (cochainOnFace a C σ * cochainOnFace b D σ)

/-- The function `crossFaces` is reduced. -/
theorem isReduced_crossFaces {n p q : ℕ} (a : S _⦋p⦌ → ZMod 2) (b : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n⦌) : CupI.IsReduced (crossFaces a b σ) where
  first := by funext B C D; simp [crossFaces, cochainOnFace_empty]
  second A := by funext C D; simp [crossFaces, cochainOnFace_empty]
  third A B := by funext D; simp [crossFaces, cochainOnFace_empty]
  fourth A B C := by simp [crossFaces, cochainOnFace_empty]

/-- The function `crossFaces` is symmetric. -/
theorem fourExchange_crossFaces {n p q : ℕ} (a : S _⦋p⦌ → ZMod 2) (b : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n⦌) : CupI.fourExchange (crossFaces a b σ) = crossFaces a b σ := by
  funext A B C D
  exact mul_comm _ _

/-- The values of a cocycle on the faces of a face add up to `0`. -/
theorem sum_cochainOnFace_erase {n p : ℕ} {u : S _⦋p⦌ → ZMod 2}
    (hu : ∀ τ : S _⦋p + 1⦌, ∑ j : Fin (p + 2), u (S.δ j τ) = 0) (L : Finset (Fin (n + 1)))
    (σ : S _⦋n⦌) : ∑ x ∈ L, cochainOnFace u (L.erase x) σ = 0 := by
  have h := cochainOnFace_coboundary u L σ
  simp only [CharTwo.neg_eq, one_pow, one_mul, hu] at h
  exact h.symm.trans (cochainOnFace_zero L σ)

/-- For cocycles the function `crossFaces` has boundary zero. -/
theorem fourBoundary_crossFaces {n p q : ℕ} {a : S _⦋p⦌ → ZMod 2} {b : S _⦋q⦌ → ZMod 2}
    (ha : ∀ τ : S _⦋p + 1⦌, ∑ j : Fin (p + 2), a (S.δ j τ) = 0)
    (hb : ∀ τ : S _⦋q + 1⦌, ∑ j : Fin (q + 2), b (S.δ j τ) = 0) (σ : S _⦋n⦌) :
    CupI.fourBoundary (crossFaces a b σ) = 0 := by
  funext A B C D
  simp only [CupI.fourBoundary_apply, crossFaces, ← mul_sum, ← sum_mul,
    sum_cochainOnFace_erase ha, sum_cochainOnFace_erase hb]
  simp

/-- The value of `crossFaces` on the square of the product. -/
theorem productSquare_crossFaces (k : ℕ) {n p q : ℕ} (a : S _⦋p⦌ → ZMod 2) (b : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n⦌) :
    CupI.productSquare (k + 1) univ (crossFaces a b σ) =
      cochainCupI k (p + q) (p + q) n (cochainCupI 0 p q (p + q) a b)
        (cochainCupI 0 p q (p + q) a b) σ := by
  have h : ∀ L, cochainOnFace (cochainCupI 0 p q (p + q) a b) L σ =
      CupI.diagSum 1 (fun A B => cochainOnFace a A σ * cochainOnFace b B σ) L := fun L =>
    cochainOnFace_cochainCupI 0 p q a b L σ
  rw [cochainCupI_apply, CupI.productSquare_apply]
  simp only [h, CupI.pairSum_apply, crossFaces]
  simp only [CupI.diagSum, sum_mul_sum]

/-- The value of `crossFaces` on the product of the squares. -/
theorem squareProduct_crossFaces (k : ℕ) {n p q : ℕ} (a : S _⦋p⦌ → ZMod 2) (b : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n⦌) :
    CupI.squareProduct (k + 1) univ (crossFaces a b σ) =
      ∑ x ∈ antidiagonal k, cochainCupI 0 (p + p - x.1) (q + q - x.2) n
        (cochainCupI x.1 p p (p + p - x.1) a a) (cochainCupI x.2 q q (q + q - x.2) b b) σ := by
  have h1 : ∀ A A' B B' : Finset (Fin (n + 1)), CupI.swapMiddle (crossFaces a b σ) A A' B B' =
      cochainOnFace a A σ * cochainOnFace a A' σ * (cochainOnFace b B σ * cochainOnFace b B' σ) :=
    fun A A' B B' => mul_mul_mul_comm _ _ _ _
  have h2 : CupI.swapLast (CupI.swapMiddle (crossFaces a b σ)) =
      CupI.swapMiddle (crossFaces a b σ) := by
    funext A A' B B'
    rw [h1, mul_comm (cochainOnFace b B σ), ← h1]
    rfl
  rw [CupI.squareProduct_succ]
  simp only [cochainCupI_apply, cochainOnFace_cochainCupI, CupI.tensorSum_apply,
    Function.iterate_fixed h2, CupI.diagSum_sum, CupI.pairSum_apply, h1]
  simp only [CupI.diagSum, sum_mul_sum]

/-- The cochain whose coboundary is the Cartan formula for the cup-`k` squares. -/
def cartanCochain (k : ℕ) {p q : ℕ} (n : ℕ) (a : S _⦋p⦌ → ZMod 2) (b : S _⦋q⦌ → ZMod 2)
    (σ : S _⦋n⦌) : ZMod 2 :=
  CupI.cartanHomotopy (k + 1) univ (crossFaces a b σ)

/-- For cocycles `a`, `b` modulo 2 the value of `(a b) ⌣ₖ (a b) + ∑ (a ⌣ᵢ a) (b ⌣ⱼ b)` on a simplex
is the sum of the values of the Cartan homotopy on its faces. -/
theorem cochainCupI_add_sum_eq (k : ℕ) {n p q : ℕ} {a : S _⦋p⦌ → ZMod 2} {b : S _⦋q⦌ → ZMod 2}
    (ha : ∀ τ : S _⦋p + 1⦌, ∑ j : Fin (p + 2), a (S.δ j τ) = 0)
    (hb : ∀ τ : S _⦋q + 1⦌, ∑ j : Fin (q + 2), b (S.δ j τ) = 0) (σ : S _⦋n⦌) :
    cochainCupI k (p + q) (p + q) n (cochainCupI 0 p q (p + q) a b)
          (cochainCupI 0 p q (p + q) a b) σ +
        ∑ x ∈ antidiagonal k, cochainCupI 0 (p + p - x.1) (q + q - x.2) n
          (cochainCupI x.1 p p (p + p - x.1) a a) (cochainCupI x.2 q q (q + q - x.2) b b) σ =
      ∑ j : Fin (n + 1), CupI.cartanHomotopy (k + 1) (univ.erase j) (crossFaces a b σ) := by
  have h1 := CupI.cartanHomotopy_fourBoundary k univ (isReduced_crossFaces a b σ)
  rw [fourBoundary_crossFaces ha hb, map_zero, CupI.cartanCycle_apply, fourExchange_crossFaces,
    CupI.fourFaces_add_self, map_zero, add_zero] at h1
  have h2 : ∀ x y : ZMod 2, 0 = x + y → x = y := by decide
  rw [← h2 _ _ h1, CupI.cartanSum, AddMonoidHom.add_apply, productSquare_crossFaces,
    squareProduct_crossFaces]

/-- **The Cartan formula on cochains**: for cocycles `a`, `b` modulo 2 the coboundary of
`cartanCochain k n a b` is `(a b) ⌣ₖ (a b) + ∑ (a ⌣ᵢ a) (b ⌣ⱼ b)`, the sum over `i + j = k`. -/
theorem sum_cartanCochain_δ (k : ℕ) {n p q : ℕ} {a : S _⦋p⦌ → ZMod 2} {b : S _⦋q⦌ → ZMod 2}
    (ha : ∀ τ : S _⦋p + 1⦌, ∑ j : Fin (p + 2), a (S.δ j τ) = 0)
    (hb : ∀ τ : S _⦋q + 1⦌, ∑ j : Fin (q + 2), b (S.δ j τ) = 0) (σ : S _⦋n + 1⦌) :
    ∑ j : Fin (n + 2), cartanCochain k n a b (S.δ j σ) =
      cochainCupI k (p + q) (p + q) (n + 1) (cochainCupI 0 p q (p + q) a b)
          (cochainCupI 0 p q (p + q) a b) σ +
        ∑ x ∈ antidiagonal k, cochainCupI 0 (p + p - x.1) (q + q - x.2) (n + 1)
          (cochainCupI x.1 p p (p + p - x.1) a a) (cochainCupI x.2 q q (q + q - x.2) b b) σ := by
  rw [cochainCupI_add_sum_eq k ha hb]
  refine sum_congr rfl fun j _ => ?_
  have hmap : (univ : Finset (Fin (n + 1))).map j.succAboveOrderEmb.toEmbedding =
      (univ : Finset (Fin (n + 2))).erase j := by
    ext y
    simp only [mem_map, mem_univ, true_and, mem_erase, and_true, RelEmbedding.coe_toEmbedding,
      Fin.succAboveOrderEmb_apply]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ Fin.succAbove_ne j z, fun hy => Fin.exists_succAbove_eq hy⟩
  rw [← hmap, CupI.cartanHomotopy_map, cartanCochain]
  congr 1
  funext A B C D
  simp only [crossFaces, CupI.fourPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    cochainOnFace_map_succAbove]

/-- A cocycle of degree `0` is constant on the vertices of a simplex. -/
theorem exists_cochainOnFace_eq_const {n : ℕ} {a : S _⦋0⦌ → ZMod 2}
    (ha : ∀ τ : S _⦋0 + 1⦌, ∑ j : Fin (0 + 2), a (S.δ j τ) = 0) (σ : S _⦋n⦌) :
    ∃ c : ZMod 2, ∀ A, cochainOnFace a A σ = cochainOnFace (fun _ : S _⦋0⦌ => c) A σ := by
  refine ⟨cochainOnFace a {0} σ, fun A => ?_⟩
  by_cases hA : A.card = 0 + 1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 hA
    refine Eq.trans ?_ (dif_pos hA).symm
    by_cases hx : x = 0
    · rw [hx]
    · have h := sum_cochainOnFace_erase ha {0, x} σ
      have h0 : ({0, x} : Finset (Fin (n + 1))).erase x = {0} := by
        rw [erase_insert_of_ne (Ne.symm hx), erase_singleton]
        rfl
      rw [sum_pair (Ne.symm hx), erase_insert (by simpa using Ne.symm hx), h0] at h
      exact CharTwo.add_eq_zero.1 h
  · rw [cochainOnFace, cochainOnFace, dif_neg hA, dif_neg hA]

/-- If `w` agrees with `c • u` on the faces of `σ`, then its cup-`k` square on `σ` is `c` times that
of `u`. -/
theorem cochainCupI_self_eq_mul {k p n : ℕ} {w u : S _⦋p⦌ → ZMod 2} {c : ZMod 2} {σ : S _⦋n⦌}
    (h : ∀ L, cochainOnFace w L σ = cochainOnFace (c • u) L σ) :
    cochainCupI k p p n w w σ = c * cochainCupI k p p n u u σ := by
  have h1 : cochainCupI k p p n w w σ = cochainCupI k p p n (c • u) (c • u) σ := by
    rw [cochainCupI_apply, cochainCupI_apply]
    simp only [h]
  have h2 : ∀ x y : ZMod 2, x * (x * y) = x * y := by decide
  rw [h1, map_smul, map_smul, LinearMap.smul_apply]
  exact h2 c _

end SimplicialSet

section Singular

variable {X : Type u} [TopologicalSpace X] {Q : Set X}

/-- The Cartan cochain of a cochain and of a relative cochain is relative. -/
theorem cartanCochain_mem_relativeCochains (k : ℕ) {p q : ℕ} (n : ℕ)
    (a : singularCochain X (ZMod 2) p) {b : singularCochain X (ZMod 2) q}
    (hb : b ∈ relativeCochains (ZMod 2) X (ZMod 2) Q q) :
    cartanCochain k n a b ∈ relativeCochains (ZMod 2) X (ZMod 2) Q n := by
  rw [relativeCochains, LinearMap.mem_ker] at hb ⊢
  funext σ
  have h0 : ∀ B, cochainOnFace b B
      ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id X).restrict Q))).app (op ⦋n⦌) σ) =
        0 := fun B => by
    rw [← cochainOnFace_naturality]
    exact (congrArg (fun c => cochainOnFace c B σ) hb).trans (cochainOnFace_zero B σ)
  have h : crossFaces a b ((TopCat.toSSet.map
      (TopCat.ofHom ((ContinuousMap.id X).restrict Q))).app (op ⦋n⦌) σ) = 0 := by
    funext A B C D
    rw [crossFaces, h0, mul_zero, zero_mul]
    rfl
  exact (congrArg (CupI.cartanHomotopy (k + 1) univ) h).trans (map_zero _)

/-- **The Cartan formula** for the cup-`k` squares modulo 2: for a cocycle `a` of `X` and a relative
cocycle `b` of `(X, Q)` the cochains `(a b) ⌣ₖ (a b)` and `∑ (a ⌣ᵢ a) (b ⌣ⱼ b)`, the sum over
`i + j = k`, differ by a relative coboundary. -/
theorem cartan_mem_relativeCoboundaries (k n : ℕ) {p q : ℕ}
    {a : singularCochain X (ZMod 2) p} (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) p)
    {b : singularCochain X (ZMod 2) q} (hb : b ∈ relativeCocycles (ZMod 2) X (ZMod 2) Q q) :
    cochainCupI k (p + q) (p + q) n (cochainCupI 0 p q (p + q) a b)
          (cochainCupI 0 p q (p + q) a b) +
        ∑ x ∈ antidiagonal k, cochainCupI 0 (p + p - x.1) (q + q - x.2) n
          (cochainCupI x.1 p p (p + p - x.1) a a) (cochainCupI x.2 q q (q + q - x.2) b b) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) Q n := by
  have ha' : singularCoboundary (ZMod 2) X (ZMod 2) p a = 0 := ha
  have hb' : singularCoboundary (ZMod 2) X (ZMod 2) q b = 0 := hb.2
  rw [singularCoboundary_zmod_two] at ha' hb'
  cases n with
  | zero =>
    refine (Submodule.mem_bot _).2 (funext fun σ => ?_)
    have h := cochainCupI_add_sum_eq k (congrFun ha') (congrFun hb') σ
    rw [Fin.sum_univ_one, show (univ : Finset (Fin (0 + 1))).erase 0 = ∅ from rfl,
      CupI.cartanHomotopy_empty] at h
    rw [Pi.add_apply, Finset.sum_apply]
    exact h
  | succ n =>
    refine ⟨cartanCochain k n a b, cartanCochain_mem_relativeCochains k n a hb.1, ?_⟩
    rw [singularCoboundary_zmod_two]
    funext σ
    rw [sum_cartanCochain_δ k (congrFun ha') (congrFun hb') σ, Pi.add_apply, Finset.sum_apply]

/-- A sum over the pairs with sum `2`. -/
theorem sum_antidiagonal_two {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ x ∈ antidiagonal 2, f x = f (0, 2) + f (1, 1) + f (2, 0) := by
  rw [show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl]
  simp [add_assoc]

/-- **The Cartan formula** for `Sq²` on the product of an absolute cocycle of degree `2` and a
relative cocycle of degree `2`. -/
theorem cartan_two_two {a : singularCochain X (ZMod 2) 2} {b : singularCochain X (ZMod 2) 2}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 2)
    (hb : b ∈ relativeCocycles (ZMod 2) X (ZMod 2) Q 2) :
    cochainCupI 2 4 4 6 (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 a b)
        (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 a b) +
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 4 a
        (cochainCupI 0 2 2 4 b b) +
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 3 3 (cochainCupI 1 2 2 3 a a)
        (cochainCupI 1 2 2 3 b b) +
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 4 2 (cochainCupI 0 2 2 4 a a)
        b ∈
        relativeCoboundaries (ZMod 2) X (ZMod 2) Q 6 := by
  have h := cartan_mem_relativeCoboundaries 2 6 ha hb
  simp only [← cochainCupI_zero_eq_cochainCup]
  rw [sum_antidiagonal_two] at h
  simp only [cochainCupI_top_self, Nat.reduceAdd, Nat.reduceSub] at h ⊢
  convert h using 1
  abel

/-- **The Cartan formula** for `Sq²` on the product of an absolute cocycle of degree `1` and a
relative cocycle of degree `3`. -/
theorem cartan_one_three {a : singularCochain X (ZMod 2) 1} {b : singularCochain X (ZMod 2) 3}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 1)
    (hb : b ∈ relativeCocycles (ZMod 2) X (ZMod 2) Q 3) :
    cochainCupI 2 4 4 6 (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 3 a b)
        (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 3 a b) +
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 1 5 a
        (cochainCupI 1 3 3 5 b b) +
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 4 (cochainCupI 0 1 1 2 a a)
        (cochainCupI 2 3 3 4 b b) ∈
        relativeCoboundaries (ZMod 2) X (ZMod 2) Q 6 := by
  have h := cartan_mem_relativeCoboundaries 2 6 ha hb
  simp only [← cochainCupI_zero_eq_cochainCup]
  rw [sum_antidiagonal_two] at h
  simp only [cochainCupI_top_self, Nat.reduceAdd, Nat.reduceSub,
    cochainCupI_eq_zero_of_lt_left (Nat.lt_succ_self 0), map_zero, LinearMap.zero_apply,
    add_zero] at h ⊢
  convert h using 1
  abel

/-- **The Cartan formula** for `Sq²` on the product of an absolute cocycle of degree `3` and a
relative cocycle of degree `1`. -/
theorem cartan_three_one {a : singularCochain X (ZMod 2) 3} {b : singularCochain X (ZMod 2) 1}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 3)
    (hb : b ∈ relativeCocycles (ZMod 2) X (ZMod 2) Q 1) :
    cochainCupI 2 4 4 6 (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 3 1 a b)
        (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 3 1 a b) +
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 4 2 (cochainCupI 2 3 3 4 a a)
        (cochainCupI 0 1 1 2 b b) +
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 5 1 (cochainCupI 1 3 3 5 a a)
        b ∈
        relativeCoboundaries (ZMod 2) X (ZMod 2) Q 6 := by
  have h := cartan_mem_relativeCoboundaries 2 6 ha hb
  simp only [← cochainCupI_zero_eq_cochainCup]
  rw [sum_antidiagonal_two] at h
  simp only [cochainCupI_top_self, Nat.reduceAdd, Nat.reduceSub,
    cochainCupI_eq_zero_of_lt_left (Nat.lt_succ_self 0), map_zero, zero_add] at h ⊢
  convert h using 1
  abel

/-- **The Cartan formula** for `Sq²` on the product of a cocycle of degree `0` and a cocycle of
degree `4`. -/
theorem cartan_zero_four {a : singularCochain X (ZMod 2) 0}
    (ha : a ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 0) (b : singularCochain X (ZMod 2) 4) :
    cochainCupI 2 4 4 6 (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 4 a b)
        (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 4 a b) =
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 6 a (cochainCupI 2 4 4 6 b b) := by
  have ha' : singularCoboundary (ZMod 2) X (ZMod 2) 0 a = 0 := ha
  rw [singularCoboundary_zmod_two] at ha'
  funext σ
  obtain ⟨c, hc⟩ := exists_cochainOnFace_eq_const (congrFun ha') σ
  have h : ∀ (q : ℕ) (v : singularCochain X (ZMod 2) q) (L : Finset (Fin (6 + 1))),
      cochainOnFace (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 q a v) L σ =
        cochainOnFace (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 q (fun _ => c) v) L σ := by
    intro q v L
    rw [← cochainCupI_zero_eq_cochainCup, ← cochainCupI_zero_eq_cochainCup]
    refine (cochainOnFace_cochainCupI 0 0 q a v L σ).trans
      (Eq.trans ?_ (cochainOnFace_cochainCupI 0 0 q (fun _ => c) v L σ).symm)
    simp only [hc]
  have h4 : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 4
      (fun _ => c : singularCochain X (ZMod 2) 0) b = c • b :=
    funext fun τ => cochainCup_const_left _ 4 c b τ
  refine (cochainCupI_self_eq_mul fun L =>
    (h 4 b L).trans (congrArg (cochainOnFace · L σ) h4)).trans ?_
  exact ((cochainOnFace_univ _ σ).symm.trans ((h 6 (cochainCupI 2 4 4 6 b b) univ).trans
    ((cochainOnFace_univ _ σ).trans (cochainCup_const_left _ 6 c _ σ)))).symm

/-- **The Cartan formula** for `Sq²` on the product of a cocycle of degree `4` and a cocycle of
degree `0`. -/
theorem cartan_four_zero (a : singularCochain X (ZMod 2) 4) {b : singularCochain X (ZMod 2) 0}
    (hb : b ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 0) :
    cochainCupI 2 4 4 6 (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 4 0 a b)
        (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 4 0 a b) =
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 6 0 (cochainCupI 2 4 4 6 a a) b := by
  have hb' : singularCoboundary (ZMod 2) X (ZMod 2) 0 b = 0 := hb
  rw [singularCoboundary_zmod_two] at hb'
  funext σ
  obtain ⟨c, hc⟩ := exists_cochainOnFace_eq_const (congrFun hb') σ
  have h : ∀ (p : ℕ) (v : singularCochain X (ZMod 2) p) (L : Finset (Fin (6 + 1))),
      cochainOnFace (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) p 0 v b) L σ =
        cochainOnFace (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) p 0 v (fun _ => c)) L σ := by
    intro p v L
    rw [← cochainCupI_zero_eq_cochainCup, ← cochainCupI_zero_eq_cochainCup]
    refine (cochainOnFace_cochainCupI 0 p 0 v b L σ).trans
      (Eq.trans ?_ (cochainOnFace_cochainCupI 0 p 0 v (fun _ => c) L σ).symm)
    simp only [hc]
  have h4 : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 4 0 a
      (fun _ => c : singularCochain X (ZMod 2) 0) = c • a :=
    funext fun τ => (cochainCup_const_right _ 4 a c τ).trans (mul_comm _ _)
  refine (cochainCupI_self_eq_mul fun L =>
    (h 4 a L).trans (congrArg (cochainOnFace · L σ) h4)).trans ?_
  exact ((cochainOnFace_univ _ σ).symm.trans ((h 6 (cochainCupI 2 4 4 6 a a) univ).trans
    ((cochainOnFace_univ _ σ).trans
      ((cochainCup_const_right _ 6 _ c σ).trans (mul_comm _ _))))).symm

end Singular

end AlgebraicTopology
