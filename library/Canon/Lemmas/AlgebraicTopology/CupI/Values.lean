import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.CupI.Coboundary
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Values of Steenrod's cup-`i` products

For cochains with values in a commutative ring on a simplicial set:

* `cochainCupI_naturality`: the cup-`i` products commute with pulling cochains back along a map
  of simplicial sets;
* `cochainCupI_eq_zero_of_ne`: `u ⌣ᵢ v` lives in degree `p + q - i` only;
* `cochainCupI_top`: the cup-`p` product of two `p`-cochains is their product simplex by
  simplex, so that `u ⌣ₚ u = u`;
* `cochainCupI_zero_eq_cochainCup`: the cup-`0` product is the cup product
  `AlgebraicTopology.cochainCup`;
* `cochainCupI_degree_zero_comm`: in degree `0` the products `u ⌣ᵢ v` and `v ⌣ᵢ u` agree.
-/

universe u v

open CategoryTheory Simplicial Opposite Finset

namespace AlgebraicTopology

namespace CupI

variable {α : Type*} [LinearOrder α]

/-- With one cut vertex `j` the first face is the initial segment up to `j`. -/
theorem cupIFront_singleton (s : Finset α) (j : α) :
    cupIFront s {j} = s.filter (· ≤ j) := by
  ext x
  simp only [cupIFront, mem_filter, mem_singleton]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (rfl | h)
    · exact le_rfl
    · by_contra hx
      rw [filter_singleton, if_pos (not_le.1 hx)] at h
      simp at h
  · intro hx
    rcases hx.eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [filter_singleton, if_neg (not_lt.2 hlt.le)]
      simp

/-- With one cut vertex `j` the second face is the final segment from `j`. -/
theorem cupIBack_singleton (s : Finset α) (j : α) :
    cupIBack s {j} = s.filter (j ≤ ·) := by
  ext x
  simp only [cupIBack, mem_filter, mem_singleton]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (rfl | h)
    · exact le_rfl
    · by_contra hx
      rw [filter_singleton, if_neg (fun hlt => hx hlt.le)] at h
      simp at h
  · intro hx
    rcases hx.eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [filter_singleton, if_pos hlt]
      simp

/-- A single cut vertex carries no sign. -/
theorem cupISignExponent_singleton (s : Finset α) (j : α) : cupISignExponent s {j} = 0 := by
  simp [cupISignExponent, cupIBack_empty, filter_singleton]

/-- With all vertices as cut vertices the only pair of faces is `(s, s)`, with sign `+1`. -/
theorem signedSum_card {A : Type*} [CommRing A] (s : Finset α)
    (F : Finset α → Finset α → A) : signedSum s.card F s = F s s := by
  have hf : ∀ t : Finset α, cupIFront t t = t ∧ cupIBack t t = t := fun t =>
    ⟨filter_true_of_mem fun x hx => Or.inl hx, filter_true_of_mem fun x hx => Or.inl hx⟩
  unfold signedSum
  rw [powersetCard_self, sum_singleton, (hf s).1, (hf s).2]
  have he : Even (cupISignExponent s s) := by
    refine Finset.even_sum _ fun j _ => ?_
    rw [(hf _).1, (hf _).2]
    exact Nat.even_mul_succ_self _
  rw [he.neg_one_pow, one_mul]

end CupI

variable {S : SSet.{u}} {A : Type v} [CommRing A]

/-- The face spanned by all the vertices is the simplex itself. -/
theorem simplexFaceOn_univ {n : ℕ} (h : (univ : Finset (Fin (n + 1))).card = n + 1)
    (σ : S _⦋n⦌) : simplexFaceOn S univ h σ = σ := by
  unfold simplexFaceOn
  have key : SimplexCategory.mkHom ((univ : Finset (Fin (n + 1))).orderEmbOfFin h).toOrderHom =
      𝟙 ⦋n⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    exact (orderEmbOfFin_unique h (f := fun i => i) (fun i => mem_univ i) strictMono_id).symm
  rw [key]
  simp

/-- The value of a cochain on the face spanned by all the vertices. -/
theorem cochainOnFace_univ {n : ℕ} (u : S _⦋n⦌ → A) (σ : S _⦋n⦌) :
    cochainOnFace u (univ : Finset (Fin (n + 1))) σ = u σ := by
  unfold cochainOnFace
  rw [dif_pos (by simp), simplexFaceOn_univ]

/-- Faces are natural for maps of simplicial sets. -/
theorem simplexFaceOn_naturality {T : SSet.{u}} (f : S ⟶ T) {n p : ℕ}
    (L : Finset (Fin (n + 1))) (h : L.card = p + 1) (σ : S _⦋n⦌) :
    simplexFaceOn T L h (f.app _ σ) = f.app _ (simplexFaceOn S L h σ) := by
  unfold simplexFaceOn
  rw [NatTrans.naturality_apply]

/-- The value of a pulled back cochain on a face. -/
theorem cochainOnFace_naturality {T : SSet.{u}} (f : S ⟶ T) {n p : ℕ} (u : T _⦋p⦌ → A)
    (L : Finset (Fin (n + 1))) (σ : S _⦋n⦌) :
    cochainOnFace (fun x => u (f.app _ x)) L σ = cochainOnFace u L (f.app _ σ) := by
  unfold cochainOnFace
  split_ifs with h
  · rw [simplexFaceOn_naturality]
  · rfl

/-- **Naturality of the cup-`i` products**: they commute with pulling cochains back along a map
of simplicial sets. -/
theorem cochainCupI_naturality {T : SSet.{u}} (f : S ⟶ T) (i p q n : ℕ) (u : T _⦋p⦌ → A)
    (v : T _⦋q⦌ → A) (σ : S _⦋n⦌) :
    cochainCupI i p q n (fun x => u (f.app _ x)) (fun x => v (f.app _ x)) σ =
      cochainCupI i p q n u v (f.app _ σ) := by
  rw [cochainCupI_eq_signedSum, cochainCupI_eq_signedSum]
  refine CupI.signedSum_congr fun L _ R _ _ => ?_
  rw [cochainOnFace_naturality, cochainOnFace_naturality]

/-- **The degree of a cup-`i` product**: the product of a `p`-cochain and a `q`-cochain vanishes
on the `n`-simplices unless `n + i = p + q`. -/
theorem cochainCupI_eq_zero_of_ne {i p q n : ℕ} (h : n + i ≠ p + q) (u : S _⦋p⦌ → A)
    (v : S _⦋q⦌ → A) : cochainCupI i p q n u v = 0 := by
  funext σ
  rw [cochainCupI_eq_signedSum]
  refine sum_eq_zero fun J hJ => ?_
  have hcard := CupI.card_cupIFront_add_card_cupIBack (mem_powersetCard.1 hJ).1
  rw [(mem_powersetCard.1 hJ).2, card_univ, Fintype.card_fin] at hcard
  beta_reduce
  unfold cochainOnFace
  by_cases h1 : (cupIFront univ J).card = p + 1
  · by_cases h2 : (cupIBack univ J).card = q + 1
    · exact absurd (by omega) h
    · rw [dif_neg h2, mul_zero, mul_zero]
  · rw [dif_neg h1, zero_mul, mul_zero]

/-- A face of an `n`-simplex has at most `n + 1` vertices: a cochain of degree `p > n` has the
value `0` on every face. -/
theorem cochainOnFace_eq_zero_of_lt {n p : ℕ} (h : n < p) (u : S _⦋p⦌ → A)
    (L : Finset (Fin (n + 1))) (σ : S _⦋n⦌) : cochainOnFace u L σ = 0 := by
  unfold cochainOnFace
  rw [dif_neg]
  have := card_le_univ L
  rw [Fintype.card_fin] at this
  omega

/-- A cup-`i` product whose first factor has degree greater than `n` vanishes on the
`n`-simplices. -/
theorem cochainCupI_eq_zero_of_lt_left {i p q n : ℕ} (h : n < p) (u : S _⦋p⦌ → A)
    (v : S _⦋q⦌ → A) : cochainCupI i p q n u v = 0 := by
  funext σ
  rw [cochainCupI_eq_signedSum]
  refine sum_eq_zero fun J _ => ?_
  beta_reduce
  rw [cochainOnFace_eq_zero_of_lt h, zero_mul, mul_zero]

/-- **The top cup-`i` product**: the cup-`p` product of two `p`-cochains is their product simplex
by simplex. -/
theorem cochainCupI_top (p : ℕ) (u v : S _⦋p⦌ → A) (σ : S _⦋p⦌) :
    cochainCupI p p p p u v σ = u σ * v σ := by
  rw [cochainCupI_eq_signedSum]
  have h := CupI.signedSum_card (univ : Finset (Fin (p + 1)))
    (fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
  rw [card_univ, Fintype.card_fin] at h
  rw [h, cochainOnFace_univ, cochainOnFace_univ]

/-- The cup-`p` square of a `p`-cochain modulo 2 is the cochain itself. -/
theorem cochainCupI_top_self (p : ℕ) (u : S _⦋p⦌ → ZMod 2) : cochainCupI p p p p u u = u := by
  funext σ
  rw [cochainCupI_top]
  generalize u σ = x
  revert x
  decide

/-- In degree `0` the cup-`i` products of `u`, `v` and of `v`, `u` agree. -/
theorem cochainCupI_degree_zero_comm (i p q : ℕ) (u : S _⦋p⦌ → ZMod 2) (v : S _⦋q⦌ → ZMod 2) :
    cochainCupI i p q 0 u v = cochainCupI i q p 0 v u := by
  funext σ
  rw [cochainCupI_apply, cochainCupI_apply]
  cases i with
  | zero =>
    have h1 := CupI.diagSum_card (univ : Finset (Fin (0 + 1)))
      (fun L R => cochainOnFace u L σ * cochainOnFace v R σ)
    have h2 := CupI.diagSum_card (univ : Finset (Fin (0 + 1)))
      (fun L R => cochainOnFace v L σ * cochainOnFace u R σ)
    rw [card_univ, Fintype.card_fin] at h1 h2
    rw [h1, h2, mul_comm]
  | succ i =>
    rw [CupI.diagSum_of_card_lt (by simp), CupI.diagSum_of_card_lt (by simp)]

/-- The face spanned by the initial segment up to the vertex `j` is the front face. -/
theorem simplexFaceOn_filter_le {n p : ℕ} (j : Fin (n + 1)) (hj : (j : ℕ) = p)
    (h : ((univ : Finset (Fin (n + 1))).filter (· ≤ j)).card = p + 1) (σ : S _⦋n⦌) :
    simplexFaceOn S (univ.filter (· ≤ j)) h σ = S.map (frontFace p n).op σ := by
  unfold simplexFaceOn
  congr 4
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  have hjn := j.isLt
  refine (orderEmbOfFin_unique h (f := fun i => (frontFace p n).toOrderHom i) (fun i => ?_)
    (fun a b hab => ?_)).symm
  · simp only [mem_filter, mem_univ, true_and, Fin.le_def, frontFace_val]
    have := i.isLt
    omega
  · have ha := a.isLt
    have hb := b.isLt
    simp only [Fin.lt_def, frontFace_val] at hab ⊢
    omega

/-- The face spanned by the final segment from the vertex `j` is the back face. -/
theorem simplexFaceOn_filter_ge {n q : ℕ} (j : Fin (n + 1)) (hj : (j : ℕ) + q = n)
    (h : ((univ : Finset (Fin (n + 1))).filter (j ≤ ·)).card = q + 1) (σ : S _⦋n⦌) :
    simplexFaceOn S (univ.filter (j ≤ ·)) h σ = S.map (backFace q n).op σ := by
  unfold simplexFaceOn
  congr 4
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  refine (orderEmbOfFin_unique h (f := fun i => (backFace q n).toOrderHom i) (fun i => ?_)
    (fun a b hab => ?_)).symm
  · simp only [mem_filter, mem_univ, true_and, Fin.le_def, backFace_val]
    have := i.isLt
    omega
  · have ha := a.isLt
    have hb := b.isLt
    simp only [Fin.lt_def, backFace_val] at hab ⊢
    omega

/-- **The cup-`0` product is the cup product**: on the `(p + q)`-simplices it is the product of
the value of the first cochain on the front `p`-face and of the second on the back `q`-face. -/
theorem cochainCupI_zero_eq_cochainCup (p q : ℕ) (u : S _⦋p⦌ → A) (v : S _⦋q⦌ → A) :
    cochainCupI 0 p q (p + q) u v = cochainCup (LinearMap.mul A A) p q u v := by
  funext σ
  rw [cochainCupI_eq_signedSum, cochainCup_apply]
  unfold CupI.signedSum
  rw [powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk, CupI.cupIFront_singleton, CupI.cupIBack_singleton,
    CupI.cupISignExponent_singleton, pow_zero, one_mul]
  have hp : p < p + q + 1 := by omega
  rw [sum_eq_single (⟨p, hp⟩ : Fin (p + q + 1))]
  · have h1 : ((univ : Finset (Fin (p + q + 1))).filter (· ≤ ⟨p, hp⟩)).card = p + 1 := by
      rw [show (univ : Finset (Fin (p + q + 1))).filter (· ≤ ⟨p, hp⟩) = Iic ⟨p, hp⟩ by
        ext x; simp, Fin.card_Iic]
    have h2 : ((univ : Finset (Fin (p + q + 1))).filter ((⟨p, hp⟩ : Fin (p + q + 1)) ≤ ·)).card =
        q + 1 := by
      rw [show (univ : Finset (Fin (p + q + 1))).filter ((⟨p, hp⟩ : Fin (p + q + 1)) ≤ ·) =
        Ici ⟨p, hp⟩ by ext x; simp, Fin.card_Ici]
      simp only
      omega
    unfold cochainOnFace
    rw [dif_pos h1, dif_pos h2, simplexFaceOn_filter_le ⟨p, hp⟩ rfl,
      simplexFaceOn_filter_ge ⟨p, hp⟩ rfl]
    rfl
  · intro j _ hj
    have h1 : ((univ : Finset (Fin (p + q + 1))).filter (· ≤ j)).card ≠ p + 1 := by
      rw [show (univ : Finset (Fin (p + q + 1))).filter (· ≤ j) = Iic j by ext x; simp,
        Fin.card_Iic]
      intro h
      exact hj (Fin.ext (by simpa using h))
    unfold cochainOnFace
    rw [dif_neg h1, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

end AlgebraicTopology
