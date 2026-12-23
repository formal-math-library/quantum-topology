import Canon.AlgebraicTopology.DoldKan.GammaLax.AWOne

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
  MonoidalPreadditive Opposite

noncomputable section

namespace DGNerve.AW

/-- The order-preserving map `⦋m⦌ ⟶ ⦋k⦌`, `i ↦ min (f i) k`, of a monotone `f : ℕ → ℕ`. -/
def gop (m k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) : ⦋m⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨min (f i) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
    fun _ _ h => Fin.mk_le_mk.2 (min_le_min_right _ (hf (Fin.le_iff_val_le_val.1 h)))⟩

/-- The values of `gop`. -/
theorem gop_apply (m k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (i : Fin (m + 1)) :
    ((gop m k f hf).toOrderHom i : ℕ) = min (f i) k := rfl

/-- Two `gop`s agree when their clamped values agree. -/
theorem gop_ext {m k : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ i ≤ m, min (f i) k = min (g i) k) : gop m k f hf = gop m k g hg := by
  ext i
  exact h i (Nat.le_of_lt_succ i.isLt)

/-- The composite of two `gop`s. -/
theorem gop_comp {m k l : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) :
    gop m k f hf ≫ gop k l g hg =
      gop m l (fun x => g (min (f x) k)) (fun _ _ h => hg (min_le_min_right _ (hf h))) := rfl

/-- The skip map `x ↦ x` below `i`, `x ↦ x + 1` from `i` on, is monotone. -/
theorem skip_mono (i : ℕ) : Monotone fun x : ℕ => if x < i then x else x + 1 := by
  intro a b h
  dsimp only
  split_ifs <;> omega

/-- The shift `x ↦ x + c` is monotone. -/
theorem shift_mono (c : ℕ) : Monotone fun x : ℕ => x + c := fun _ _ h => Nat.add_le_add_right h c

/-- The face `δ i` as a `gop`. -/
theorem δ_eq_gop {n : ℕ} (i : Fin (n + 2)) :
    SimplexCategory.δ i = gop n (n + 1) (fun x => if x < i then x else x + 1) (skip_mono i) := by
  ext j
  rw [gop_apply]
  simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;>
    omega

/-- The cancellation pattern behind the Alexander–Whitney identity, over any abelian group: the
last face of a front piece cancels the first face of the following back piece (the library
witness's `telescope`, with its proof). -/
theorem telescope {M : Type*} [AddCommGroup M] (n : ℕ) (A B C : ℕ → ℕ → M) (hA0 : A 0 0 = 0)
    (hB : ∀ j, B (n + 1) j = 0) (hlast : ∀ p ≤ n, A (p + 1) (p + 1) = B p 0)
    (h1 : ∀ p ≤ n, ∀ i ≤ p, A (p + 1) i = C p i)
    (h2 : ∀ p ≤ n, ∀ j < n + 1 - p, B p (j + 1) = C p (p + 1 + j)) :
    ∑ p ∈ Finset.range (n + 1 + 1), (∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A p i +
      ((-1 : ℤ) ^ p) • ∑ j ∈ Finset.range (n + 1 - p + 1), ((-1 : ℤ) ^ j) • B p j) =
    ∑ p ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ i) • C p i := by
  have eA : ∑ p ∈ Finset.range (n + 1 + 1), ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A p i =
      ∑ p ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A (p + 1) i +
        ((-1 : ℤ) ^ (p + 1)) • A (p + 1) (p + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, Finset.sum_range_one, pow_zero, hA0, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_range_succ _ _
  have eB : ∑ p ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ p) •
        ∑ j ∈ Finset.range (n + 1 - p + 1), ((-1 : ℤ) ^ j) • B p j =
      ∑ p ∈ Finset.range (n + 1), ((-1 : ℤ) ^ p) •
        (∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (j + 1)) • B p (j + 1) + B p 0) := by
    rw [Finset.sum_range_succ]
    simp only [hB, smul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_range_succ', pow_zero, one_smul]
  have eC : ∀ p ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ i) • C p i =
        ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • C p i +
          ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (p + 1 + j)) • C p (p + 1 + j) := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [show n + 1 + 1 = (p + 1) + (n + 1 - p) by omega, Finset.sum_range_add]
  rw [Finset.sum_add_distrib, eA, eB, ← Finset.sum_add_distrib, Finset.sum_congr rfl eC]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  have s1 : ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A (p + 1) i =
      ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • C p i :=
    Finset.sum_congr rfl fun i hi => by
      rw [h1 p (by omega) i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]
  have s2 : ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (j + 1)) • B p (j + 1) =
      ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (j + 1)) • C p (p + 1 + j) :=
    Finset.sum_congr rfl fun j hj => by rw [h2 p (by omega) j (Finset.mem_range.1 hj)]
  rw [s1, s2, hlast p (by omega), smul_add, Finset.smul_sum]
  have e : ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ p) • ((-1 : ℤ) ^ (j + 1)) •
      C p (p + 1 + j) =
      ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (p + 1 + j)) • C p (p + 1 + j) :=
    Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← pow_add, add_assoc, add_comm 1 j]
  rw [e, pow_succ]
  module

/-- `(∑ cᵢ • fᵢ) ⊗ g = ∑ cᵢ • (fᵢ ⊗ g)`. -/
theorem zsmul_sum_tensor {P Q R S : A} {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (P ⟶ Q)) (g : R ⟶ S) :
    (∑ i ∈ s, c i • f i) ⊗ₘ g = ∑ i ∈ s, c i • (f i ⊗ₘ g) := by
  rw [sum_tensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_def, tensorHom_def, ← Preadditive.zsmul_comp]
  congr 1
  exact ((tensoringRight A).obj R).map_zsmul

/-- `g ⊗ (∑ cᵢ • fᵢ) = ∑ cᵢ • (g ⊗ fᵢ)`. -/
theorem tensor_zsmul_sum {P Q R S : A} {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (P ⟶ Q)) (g : R ⟶ S) :
    g ⊗ₘ (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • (g ⊗ₘ f i) := by
  rw [tensor_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_def', tensorHom_def', ← Preadditive.zsmul_comp]
  congr 1
  exact ((tensoringLeft A).obj R).map_zsmul

/-- The differential of `C_*(Z)` with its faces written as `gop`s. -/
theorem d_gop (Z : SimplicialObject A) (p : ℕ) :
    ((alternatingFaceMapComplex A).obj Z).d (p + 1) p =
      ∑ i ∈ Finset.range (p + 2), ((-1 : ℤ) ^ i) • Z.map (gop p (p + 1) _ (skip_mono i)).op := by
  refine (AlternatingFaceMapComplex.obj_d_eq Z p).trans ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ((-1 : ℤ) ^ i) • Z.map (gop p (p + 1) _ (skip_mono i)).op)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimplicialObject.δ, δ_eq_gop]

/-- `Z(g) ∘ Z(f)` for two `gop`s is `Z` of the composite `gop`. -/
theorem map_map_gop (Z : SimplicialObject A) {a b c : ℕ} {f g : ℕ → ℕ} (hf : Monotone f)
    (hg : Monotone g) : Z.map (gop b c f hf).op ≫ Z.map (gop a b g hg).op =
      Z.map (gop a c (fun x => f (min (g x) b))
        (fun _ _ h => hf (min_le_min_right _ (hg h)))).op := by
  rw [← Functor.map_comp, ← op_comp, gop_comp]

variable (X Y : SimplicialObject A)

/-- The elementary tensor `a ⊗ b` placed in degree `n` of `C_*(X) ⊗ C_*(Y)` (zero unless
`p + q = n`). -/
def T (n : ℕ) {W V : A} {p q : ℕ} (a : W ⟶ X _⦋p⦌) (b : V ⟶ Y _⦋q⦌) : W ⊗ V ⟶ (tensorC X Y).X n :=
  (a ⊗ₘ b) ≫ ιMapBifunctorOrZero ((alternatingFaceMapComplex A).obj X)
    ((alternatingFaceMapComplex A).obj Y) (curriedTensor A) (ComplexShape.down ℕ) p q n

/-- `T` vanishes off its degree. -/
theorem T_eq_zero (n : ℕ) {W V : A} {p q : ℕ} (a : W ⟶ X _⦋p⦌) (b : V ⟶ Y _⦋q⦌)
    (h : p + q ≠ n) : T X Y n a b = 0 := by
  rw [T, ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, comp_zero]

/-- `T` absorbs a tensor on the left. -/
theorem tensor_T (n : ℕ) {W V W' V' : A} {p q : ℕ} (x : W' ⟶ W) (y : V' ⟶ V)
    (a : W ⟶ X _⦋p⦌) (b : V ⟶ Y _⦋q⦌) : (x ⊗ₘ y) ≫ T X Y n a b = T X Y n (x ≫ a) (y ≫ b) := by
  rw [T, T, tensorHom_comp_tensorHom_assoc]

/-- The differential of `C_*(X) ⊗ C_*(Y)` on an elementary tensor, faces written as `gop`s. -/
theorem T_D (k : ℕ) {W V : A} {p q : ℕ} (a : W ⟶ X _⦋p⦌) (b : V ⟶ Y _⦋q⦌) (h : p + q = k + 1) :
    T X Y (k + 1) a b ≫ (tensorC X Y).d (k + 1) k =
      ∑ i ∈ Finset.range (p + 1),
        ((-1 : ℤ) ^ i) • T X Y k (a ≫ X.map (gop (p - 1) p _ (skip_mono i)).op) b +
      ((-1 : ℤ) ^ p) • ∑ j ∈ Finset.range (q + 1), ((-1 : ℤ) ^ j) •
        T X Y k a (b ≫ Y.map (gop (q - 1) q _ (skip_mono j)).op) := by
  rw [T, ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, mapBifunctor.d_eq, Preadditive.comp_add]
  simp only [Category.assoc, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  congr 1
  · rcases p with _ | p
    · rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by
        rw [ChainComplex.next_nat_zero]; exact fun h ↦ absurd h (by decide)), comp_zero,
        Finset.sum_range_one, T_eq_zero _ _ _ _ _ (by omega), smul_zero]
    · rw [mapBifunctor.d₁_eq' _ _ _ _ (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl)]
      have e : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (p + 1, q) = 1 := rfl
      rw [e, one_smul, F_left, tensorHom_comp_tensorHom_assoc, idC, Category.comp_id, d_gop]
      simp only [Preadditive.comp_sum, Preadditive.comp_zsmul]
      rw [zsmul_sum_tensor, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp]
      rfl
  · rcases q with _ | q
    · rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by
        rw [ChainComplex.next_nat_zero]; exact fun h ↦ absurd h (by decide)), comp_zero,
        Finset.sum_range_one, T_eq_zero _ _ _ _ _ (by omega), smul_zero, smul_zero]
    · rw [mapBifunctor.d₂_eq' _ _ _ _ _ (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl)]
      have e : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (p, q + 1) = (-1 : ℤˣ) ^ p := rfl
      rw [e, Units.smul_def, Preadditive.comp_zsmul]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      rw [F_right, tensorHom_comp_tensorHom_assoc, idC, Category.comp_id, d_gop]
      simp only [Preadditive.comp_sum, Preadditive.comp_zsmul]
      rw [tensor_zsmul_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp]
      rfl

/-- `T` depends on its `gop`s only through their clamped values. -/
theorem T_congr (n N : ℕ) {W V : A} (a : W ⟶ X _⦋N⦌) (b : V ⟶ Y _⦋N⦌) {p p' q q' : ℕ}
    {f f' g g' : ℕ → ℕ} (hf : Monotone f) (hf' : Monotone f') (hg : Monotone g)
    (hg' : Monotone g') (hp : p = p') (hq : q = q') (ef : ∀ i ≤ p, min (f i) N = min (f' i) N)
    (eg : ∀ j ≤ q, min (g j) N = min (g' j) N) :
    T X Y n (a ≫ X.map (gop p N f hf).op) (b ≫ Y.map (gop q N g hg).op) =
      T X Y n (a ≫ X.map (gop p' N f' hf').op) (b ≫ Y.map (gop q' N g' hg').op) := by
  subst hp hq
  rw [gop_ext hf hf' ef, gop_ext hg hg' eg]

/-- The front `p`-face `⦋p⦌ ⟶ ⦋n⦌`, `i ↦ i`. -/
def front (p n : ℕ) : ⦋p⦌ ⟶ ⦋n⦌ := gop p n (fun x => x) monotone_id

/-- The back `q`-face `⦋q⦌ ⟶ ⦋n⦌`, `j ↦ j + (n - q)`. -/
def back (q n : ℕ) : ⦋q⦌ ⟶ ⦋n⦌ := gop q n (fun x => x + (n - q)) (shift_mono _)

/-- The Alexander–Whitney sum `∑_{p ≤ n} a⌊0..p⌋ ⊗ b⌊p..n⌋`, precomposed with `a ⊗ b`. -/
def awG (n : ℕ) {W V : A} (a : W ⟶ X _⦋n⦌) (b : V ⟶ Y _⦋n⦌) : W ⊗ V ⟶ (tensorC X Y).X n :=
  ∑ p ∈ Finset.range (n + 1), T X Y n (a ≫ X.map (front p n).op) (b ≫ Y.map (back (n - p) n).op)

/-- The Alexander–Whitney identity `AW ∘ d = ∑ (-1)^i AW ∘ (δ_i ⊗ δ_i)`. -/
theorem awG_D (n : ℕ) {W V : A} (a : W ⟶ X _⦋n + 1⦌) (b : V ⟶ Y _⦋n + 1⦌) :
    awG X Y (n + 1) a b ≫ (tensorC X Y).d (n + 1) n =
      ∑ i ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ i) • awG X Y n
        (a ≫ X.map (gop n (n + 1) _ (skip_mono i)).op)
        (b ≫ Y.map (gop n (n + 1) _ (skip_mono i)).op) := by
  simp only [awG, Finset.smul_sum, Preadditive.sum_comp]
  rw [Finset.sum_congr rfl fun p hp => T_D X Y n _ _
    (by have := Finset.mem_range.1 hp; omega)]
  conv_rhs => rw [Finset.sum_comm]
  simp only [front, back, Category.assoc, map_map_gop]
  refine telescope n _ _ _ ?_ ?_ ?_ ?_ ?_
  · exact T_eq_zero _ _ _ _ _ (by omega)
  · exact fun j => T_eq_zero _ _ _ _ _ (by omega)
  · intro p hp
    exact T_congr X Y _ _ _ _ _ _ _ _ (by omega) (by omega)
      (fun i hi => by split_ifs <;> omega) (fun i hi => by split_ifs <;> omega)
  · intro p hp i hi
    exact T_congr X Y _ _ _ _ _ _ _ _ (by omega) (by omega)
      (fun x hx => by split_ifs <;> omega) (fun x hx => by split_ifs <;> omega)
  · intro p hp j hj
    exact T_congr X Y _ _ _ _ _ _ _ _ (by omega) (by omega)
      (fun x hx => by split_ifs <;> omega) (fun x hx => by split_ifs <;> omega)

/-- `awG` absorbs a tensor on the left. -/
theorem tensor_awG (n : ℕ) {W V W' V' : A} (x : W' ⟶ W) (y : V' ⟶ V)
    (a : W ⟶ X _⦋n⦌) (b : V ⟶ Y _⦋n⦌) : (x ⊗ₘ y) ≫ awG X Y n a b = awG X Y n (x ≫ a) (y ≫ b) := by
  rw [awG, awG, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [tensor_T, Category.assoc, Category.assoc]

/-- The front face of Canon's AW is `front`. -/
theorem subinterval_front (n i : ℕ) (h : 0 + i ≤ n) :
    SimplexCategory.subinterval 0 i h = front i n := by
  ext j
  have hj : (j : ℕ) < i + 1 := j.isLt
  exact (show (j : ℕ) + 0 = min (j : ℕ) n by omega)

/-- The back face of Canon's AW is `back`. -/
theorem subinterval_back (n i : ℕ) (h : i + (n - i) ≤ n) :
    SimplexCategory.subinterval i (n - i) h = back (n - i) n := by
  ext j
  have hj : (j : ℕ) < n - i + 1 := j.isLt
  exact (show (j : ℕ) + i = min ((j : ℕ) + (n - (n - i))) n by omega)

/-- Canon's `alexanderWhitneyApp` is `awG` at the identities. -/
theorem awApp_eq (n : ℕ) :
    SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y n = awG X Y n (𝟙 _) (𝟙 _) := by
  rw [SimplicialObject.alexanderWhitneyApp, awG, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T, Category.id_comp, Category.id_comp,
    ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (show (i : ℕ) + (n - i) = n by have := i.isLt; omega),
    subinterval_front, subinterval_back, ← Category.assoc, F_tensor]

/-- The faces of the diagonal, as tensors. -/
theorem diag_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (diag X Y).map f = X.map f ⊗ₘ Y.map f :=
  F_tensor _ _

/-- H1: the degreewise Alexander–Whitney maps `AW_p` commute with the differentials, in every
degree (Construction 1.2.3.22). -/
theorem awComm : AWComm X Y := by
  intro n
  rw [awApp_eq, awApp_eq, awG_D, d_gop, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, diag_map, tensor_awG, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.comp_id]

/-- M1 without hypothesis: the Alexander–Whitney chain map `C_*(X ⊗ Y) → C_*(X) ⊗ C_*(Y)`.
Auxiliary. Only `F = ⊗` on `ModuleCat ℤ`; the print has any multi-additive `F`. -/
def alexanderWhitneyChainMap :
    (alternatingFaceMapComplex A).obj (diag X Y) ⟶ tensorC X Y :=
  alexanderWhitney X Y (awComm X Y)

end DGNerve.AW

end
