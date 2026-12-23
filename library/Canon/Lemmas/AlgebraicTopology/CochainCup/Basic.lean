/-
The coface map `δ i` of the simplex category fixes the vertices below `i`.
-/
import Canon.Lemmas.AlgebraicTopology.CochainCup.Basic.Basic

/-!
# The coface map `δ i` of the simplex category fixes the vertices below `i`

## Main results

* `AlgebraicTopology.simplexδ_val_of_lt`: the coface map `δ i` of the simplex category fixes the
  vertices below `i`.
* `AlgebraicTopology.simplexδ_val_of_le`: the coface map `δ i` of the simplex category shifts the
  vertices from `i` on by one.
* `AlgebraicTopology.simplexHom_ext_val`: morphisms of the simplex category are equal when they
  agree on vertices.
* `AlgebraicTopology.simplexHom_comp_val`: the value of a composite of morphisms of the simplex
  category on a vertex.
* `AlgebraicTopology.frontFace_comp_δ`: omitting a vertex of index `i ≤ p + 1` commutes with passing
  to the front face.
* `AlgebraicTopology.frontFace_comp_δ_of_lt`: omitting a vertex of index above `p` does not change
  the front `p`-face.
* `AlgebraicTopology.backFace_comp_δ_of_le`: omitting a vertex of index at most `n - q` does not
  change the back `q`-face.
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section Faces

theorem frontFace_val (p n : ℕ) (i : Fin (p + 1)) :
    ((frontFace p n).toOrderHom i).val = min i.val n := rfl

theorem backFace_val (q n : ℕ) (i : Fin (q + 1)) :
    ((backFace q n).toOrderHom i).val = n - (q - i.val) := rfl

/-- The coface map `δ i` of the simplex category fixes the vertices below `i`. -/
theorem simplexδ_val_of_lt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : j.val < i.val) :
    ((SimplexCategory.δ i).toOrderHom j).val = j.val := by
  simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply]
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
  rfl

/-- The coface map `δ i` of the simplex category shifts the vertices from `i` on by one. -/
theorem simplexδ_val_of_le {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (h : i.val ≤ j.val) :
    ((SimplexCategory.δ i).toOrderHom j).val = j.val + 1 := by
  simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply]
  rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
  rfl

/-- Morphisms of the simplex category are equal when they agree on vertices. -/
theorem simplexHom_ext_val {a b : ℕ} (f g : ⦋a⦌ ⟶ ⦋b⦌)
    (h : ∀ i : Fin (a + 1), (f.toOrderHom i).val = (g.toOrderHom i).val) : f = g := by
  ext i
  exact h i

/-- The value of a composite of morphisms of the simplex category on a vertex. -/
theorem simplexHom_comp_val {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (i : Fin (a + 1)) :
    ((f ≫ g).toOrderHom i).val = (g.toOrderHom (f.toOrderHom i)).val := rfl

/-- Omitting a vertex of index `i ≤ p + 1` commutes with passing to the front face. -/
theorem frontFace_comp_δ {p n : ℕ} (hpn : p ≤ n) (i : Fin (n + 2)) (i' : Fin (p + 2))
    (hi : i.val = i'.val) :
    frontFace p n ≫ SimplexCategory.δ i = SimplexCategory.δ i' ≫ frontFace (p + 1) (n + 1) := by
  apply simplexHom_ext_val
  intro j
  have hj := j.isLt
  rw [simplexHom_comp_val, simplexHom_comp_val, frontFace_val]
  by_cases h : j.val < i.val
  · rw [simplexδ_val_of_lt _ _ (by rw [frontFace_val]; exact (min_le_left _ _).trans_lt h),
      frontFace_val,
      simplexδ_val_of_lt _ _ (h.trans_eq hi)]
    omega
  · rw [simplexδ_val_of_le _ _ (by rw [frontFace_val]; omega), frontFace_val,
      simplexδ_val_of_le _ _ (hi.symm.trans_le (not_lt.1 h))]
    omega

/-- Omitting a vertex of index above `p` does not change the front `p`-face. -/
theorem frontFace_comp_δ_of_lt {p n : ℕ} (hpn : p ≤ n) (i : Fin (n + 2)) (hi : p < i.val) :
    frontFace p n ≫ SimplexCategory.δ i = frontFace p (n + 1) := by
  apply simplexHom_ext_val
  intro j
  have hj := j.isLt
  rw [simplexHom_comp_val, frontFace_val,
    simplexδ_val_of_lt _ _ (by rw [frontFace_val]; omega), frontFace_val]
  omega

/-- Omitting a vertex of index at most `n - q` does not change the back `q`-face. -/
theorem backFace_comp_δ_of_le {q n : ℕ} (hqn : q ≤ n) (i : Fin (n + 2)) (hi : i.val ≤ n - q) :
    backFace q n ≫ SimplexCategory.δ i = backFace q (n + 1) := by
  apply simplexHom_ext_val
  intro j
  have hj := j.isLt
  rw [simplexHom_comp_val, backFace_val,
    simplexδ_val_of_le _ _ (by rw [backFace_val]; omega), backFace_val]
  omega

/-- Omitting a vertex of index `n - q + i'` commutes with passing to the back face. -/
theorem backFace_comp_δ {q n : ℕ} (hqn : q ≤ n) (i : Fin (n + 2)) (i' : Fin (q + 2))
    (hi : i.val = n - q + i'.val) :
    backFace q n ≫ SimplexCategory.δ i = SimplexCategory.δ i' ≫ backFace (q + 1) (n + 1) := by
  apply simplexHom_ext_val
  intro j
  have hj := j.isLt
  have hi' := i'.isLt
  rw [simplexHom_comp_val, simplexHom_comp_val, backFace_val]
  by_cases h : j.val < i'.val
  · rw [simplexδ_val_of_lt _ _ (by rw [backFace_val]; omega), backFace_val,
      simplexδ_val_of_lt _ _ (by omega)]
    omega
  · rw [simplexδ_val_of_le _ _ (by rw [backFace_val]; omega), backFace_val,
      simplexδ_val_of_le _ _ (not_lt.1 h)]
    omega

end Faces

section General

variable {R : Type w} [CommRing R] (S : SSet.{u})
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The combinatorial core of the Leibniz rule: an alternating sum over `p + q + 2` indices
splits into the alternating sums over the first `p + 2` and the last `q + 2` indices, the two
middle terms cancelling. -/
theorem alternating_sum_split {M : Type*} [AddCommGroup M] (p q : ℕ)
    (u : Fin (p + 2) → M) (v : Fin (q + 2) → M) (w : Fin (p + q + 2) → M)
    (h1 : ∀ (i : Fin (p + q + 2)) (i' : Fin (p + 2)), i.val = i'.val → i.val ≤ p → w i = u i')
    (h2 : ∀ (i : Fin (p + q + 2)) (j' : Fin (q + 2)), i.val = p + j'.val → 1 ≤ j'.val →
      w i = v j')
    (h3 : u (Fin.last (p + 1)) = v 0) :
    ∑ i : Fin (p + q + 2), (-1 : ℤ) ^ (i : ℕ) • w i =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • u i +
        (-1 : ℤ) ^ p • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • v j := by
  have hcast : (p + 1) + (q + 1) = p + q + 2 := by omega
  rw [← Fin.sum_congr' _ hcast, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := p + 1),
    Fin.sum_univ_succ (n := q + 1)]
  have e1 : ∀ a : Fin (p + 1),
      (-1 : ℤ) ^ ((Fin.cast hcast (Fin.castAdd (q + 1) a) : Fin (p + q + 2)) : ℕ) •
        w (Fin.cast hcast (Fin.castAdd (q + 1) a)) =
      (-1 : ℤ) ^ ((Fin.castSucc a : Fin (p + 2)) : ℕ) • u (Fin.castSucc a) := by
    intro a
    have ha := a.isLt
    rw [h1 (Fin.cast hcast (Fin.castAdd (q + 1) a)) (Fin.castSucc a) (by simp) (by simp; omega)]
    simp
  have e2 : ∀ b : Fin (q + 1),
      (-1 : ℤ) ^ ((Fin.cast hcast (Fin.natAdd (p + 1) b) : Fin (p + q + 2)) : ℕ) •
        w (Fin.cast hcast (Fin.natAdd (p + 1) b)) =
      (-1 : ℤ) ^ p • ((-1 : ℤ) ^ ((Fin.succ b : Fin (q + 2)) : ℕ) • v (Fin.succ b)) := by
    intro b
    rw [h2 (Fin.cast hcast (Fin.natAdd (p + 1) b)) (Fin.succ b) (by simp; omega) (by simp)]
    rw [smul_smul, ← pow_add]
    congr 2
    simp
    omega
  simp only [e1, e2, ← Finset.smul_sum, smul_add, h3]
  simp only [Fin.val_last, Fin.val_zero, pow_zero, one_smul, pow_succ, mul_neg, mul_one, neg_smul]
  abel

variable {S}

/-- The cup product of cochains is the auxiliary product in degree `p + q`. -/
theorem cochainCup_eq_cochainCupAux (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) :
    (cochainCup m p q : (S _⦋p⦌ → A) →ₗ[R] (S _⦋q⦌ → B) →ₗ[R] (S _⦋p + q⦌ → C)) =
      cochainCupAux m p q (p + q) :=
  rfl

/-- The value of the cup product of two cochains on a simplex: the pairing of the value of the
first on the front face with the value of the second on the back face. -/
theorem cochainCup_apply (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ) (φ : S _⦋p⦌ → A)
    (ψ : S _⦋q⦌ → B) (s : S _⦋p + q⦌) :
    cochainCup m p q φ ψ s =
      m (φ (S.map (frontFace p (p + q)).op s)) (ψ (S.map (backFace q (p + q)).op s)) :=
  rfl

/-- Pulling a simplex back along a composite of morphisms of the simplex category. -/
theorem sset_map_map (S : SSet.{u}) {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (s : S.obj (op c)) : S.map f.op (S.map g.op s) = S.map (f ≫ g).op s := by
  rw [op_comp, S.map_comp]
  rfl

/-- The **Leibniz rule** for the cup product of cochains on any simplicial set, written with the
alternating sums over faces: `d (φ ⌣ ψ) = d φ ⌣ ψ + (-1) ^ p • φ ⌣ d ψ` for a `p`-cochain `φ`
and a `q`-cochain `ψ`. -/
theorem cochainCupAux_leibniz (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ)
    (φ : S _⦋p⦌ → A) (ψ : S _⦋q⦌ → B) (s : S _⦋p + q + 1⦌) :
    ∑ i : Fin (p + q + 2), (-1 : ℤ) ^ (i : ℕ) • cochainCupAux m p q (p + q) φ ψ (S.δ i s) =
      cochainCupAux m (p + 1) q (p + q + 1)
          (fun t => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ (S.δ i t)) ψ s +
        (-1 : ℤ) ^ p • cochainCupAux m p (q + 1) (p + q + 1) φ
          (fun t => ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • ψ (S.δ j t)) s := by
  simp only [cochainCupAux_apply, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  have key := alternating_sum_split p q
    (fun i' : Fin (p + 2) => m (φ (S.map (SimplexCategory.δ i' ≫ frontFace (p + 1) (p + q + 1)).op s))
      (ψ (S.map (backFace q (p + q + 1)).op s)))
    (fun j' : Fin (q + 2) => m (φ (S.map (frontFace p (p + q + 1)).op s))
      (ψ (S.map (SimplexCategory.δ j' ≫ backFace (q + 1) (p + q + 1)).op s)))
    (fun i : Fin (p + q + 2) => m (φ (S.map (frontFace p (p + q) ≫ SimplexCategory.δ i).op s))
      (ψ (S.map (backFace q (p + q) ≫ SimplexCategory.δ i).op s)))
    (by
      intro i i' hi hip
      simp only
      rw [frontFace_comp_δ (Nat.le_add_right p q) i i' hi,
        backFace_comp_δ_of_le (Nat.le_add_left q p) i
            (Nat.le_sub_of_add_le (Nat.add_le_add hip le_rfl))])
    (by
      intro i j' hi hj
      simp only
      rw [frontFace_comp_δ_of_lt (Nat.le_add_right p q) i
          ((lt_add_of_pos_right _ (Nat.lt_of_succ_le hj)).trans_eq hi.symm),
        backFace_comp_δ (Nat.le_add_left q p) i j' (by omega)])
    (by
      simp only
      rw [← frontFace_comp_δ (Nat.le_add_right p q) ⟨p + 1, add_lt_add_of_le_of_lt
          (Nat.le_add_right _ _) one_lt_two⟩ (Fin.last (p + 1)) rfl,
        frontFace_comp_δ_of_lt (Nat.le_add_right p q) _ (by simp),
        ← backFace_comp_δ (Nat.le_add_left q p) ⟨p, lt_add_of_le_of_pos (Nat.le_add_right _ _)
            zero_lt_two⟩ 0 (by simp),
        backFace_comp_δ_of_le (Nat.le_add_left q p) _ (by simp)])
  simp only [SimplicialObject.δ, sset_map_map]
  simp only [← sset_map_map] at key ⊢
  exact key

/-- Pulling a simplex back along the back face of full dimension is a change of the name of its
degree. -/
theorem map_backFace_self (S : SSet.{u}) (q n : ℕ) (h : n = q) (t : S _⦋n⦌) :
    S.map (backFace q n).op t = cast (congrArg (fun k => S _⦋k⦌) h) t := by
  subst h
  have h2 : backFace n n = 𝟙 _ := by
    refine simplexHom_ext_val _ _ fun i => ?_
    rw [backFace_val]
    have : i.val < n + 1 := i.isLt
    show n - (n - i.val) = i.val
    omega
  rw [h2]
  simp

/-- Naturality of the cup product of cochains: it commutes with pulling cochains back along a map
of simplicial sets. -/
theorem cochainCup_naturality {T : SSet.{u}} (f : S ⟶ T) (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ)
    (φ : T _⦋p⦌ → A) (ψ : T _⦋q⦌ → B) (s : S _⦋p + q⦌) :
    cochainCup m p q (fun x => φ (f.app _ x)) (fun x => ψ (f.app _ x)) s =
      cochainCup m p q φ ψ (f.app _ s) := by
  show m (φ (f.app _ (S.map (frontFace p (p + q)).op s)))
      (ψ (f.app _ (S.map (backFace q (p + q)).op s))) =
    m (φ (T.map (frontFace p (p + q)).op (f.app _ s)))
      (ψ (T.map (backFace q (p + q)).op (f.app _ s)))
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]

end General

section Singular

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The **Leibniz rule** for the cup product of singular cochains:
`δ (φ ⌣ ψ) = δ φ ⌣ ψ + (-1) ^ p • φ ⌣ δ ψ` for a `p`-cochain `φ` and a `q`-cochain `ψ`. -/
theorem singularCoboundary_cochainCupAux (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ)
    (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A)
    (ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B) :
    singularCoboundary R X C (p + q) (cochainCupAux m p q (p + q) φ ψ) =
      cochainCupAux m (p + 1) q (p + q + 1) (singularCoboundary R X A p φ) ψ +
        (-1 : ℤ) ^ p • cochainCupAux m p (q + 1) (p + q + 1) φ (singularCoboundary R X B q ψ) := by
  funext σ
  exact cochainCupAux_leibniz m p q φ ψ σ

/-- The cup product of two singular cocycles is a cocycle. -/
theorem cochainCup_mem_singularCocycles (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A}
    {ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B} (hφ : φ ∈ singularCocyclesB R X A p)
    (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCup m p q φ ψ ∈ singularCocyclesB R X C (p + q) := by
  rw [mem_singularCocycles] at hφ hψ ⊢
  rw [cochainCup_eq_cochainCupAux, singularCoboundary_cochainCupAux, hφ, hψ]
  simp

end Singular

end AlgebraicTopology
