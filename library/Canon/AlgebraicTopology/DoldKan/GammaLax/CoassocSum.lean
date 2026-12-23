import Canon.AlgebraicTopology.DoldKan.GammaLax.Associator
import Mathlib.Algebra.BigOperators.Intervals

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
  MonoidalPreadditive Opposite DGNerve DGNerve.AW

noncomputable section

namespace DGNerve.AWAssoc

/-- The unnormalized complex `C_*(X)`. -/
abbrev CC (X : SimplicialObject A) : ChainComplex A ℕ := (alternatingFaceMapComplex A).obj X

/-- The summand inclusion of a tensor of complexes, or zero. -/
local notation "ιZ" K₁:max K₂:max p:max q:max n:max =>
  ιMapBifunctorOrZero K₁ K₂ (curriedTensor A) (ComplexShape.down ℕ) p q n

/-- `ιZ` commutes with `mapBifunctorMap`. -/
theorem ιZ_mapBifunctorMap {K₁ K₂ L₁ L₂ : ChainComplex A ℕ} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂)
    (p q n : ℕ) :
    ιZ K₁ K₂ p q n ≫ (mapBifunctorMap f g (curriedTensor A) (ComplexShape.down ℕ)).f n =
      (f.f p ⊗ₘ g.f q) ≫ ιZ L₁ L₂ p q n := by
  by_cases h : p + q = n
  · rw [ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h, ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ h,
      ι_mapBifunctorMap, ← Category.assoc, F_tensor]
  · rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h,
      ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, zero_comp, comp_zero]

/-- Tα with `ιZ`: on a summand, the associator is `α_` of `A`. -/
theorem ιZ_associator (K₁ K₂ K₃ : ChainComplex A ℕ) (p q r i n : ℕ) (h : p + q = i) :
    (ιZ K₁ K₂ p q i ▷ K₃.X r) ≫ ιZ (K₁ ⊗ K₂) K₃ i r n ≫ (α_ K₁ K₂ K₃).hom.f n =
      (α_ _ _ _).hom ≫ (K₁.X p ◁ ιZ K₂ K₃ q r (q + r)) ≫ ιZ K₁ (K₂ ⊗ K₃) p (q + r) n := by
  subst h
  rw [ιMapBifunctorOrZero_eq _ _ _ _ p q (p + q) rfl,
    ιMapBifunctorOrZero_eq _ _ _ _ q r (q + r) rfl]
  by_cases hn : p + q + r = n
  · subst hn
    rw [ιMapBifunctorOrZero_eq _ _ _ _ (p + q) r (p + q + r) rfl,
      ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (add_assoc p q r).symm]
    exact ι_associator_hom K₁ K₂ K₃ p q r
  · rw [ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ hn,
      ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ (show p + (q + r) ≠ n by omega)]
    simp only [zero_comp, comp_zero]

variable (X Y Z : SimplicialObject A)

/-- The elementary tensor `a ⊗ (b ⊗ c)` in degree `n` of `C_*(X) ⊗ (C_*(Y) ⊗ C_*(Z))`, the inner
tensor placed in degree `m` (zero off the degrees). -/
def T3 (n m : ℕ) {W V U : A} {p q r : ℕ} (a : W ⟶ X _⦋p⦌) (b : V ⟶ Y _⦋q⦌) (c : U ⟶ Z _⦋r⦌) :
    W ⊗ (V ⊗ U) ⟶ (CC X ⊗ tensorC Y Z).X n :=
  (a ⊗ₘ T Y Z m b c) ≫ ιZ (CC X) (tensorC Y Z) p m n

/-- `T3` depends on its `gop`s only through their clamped values. -/
theorem T3_congr (n m m' N : ℕ) {p p' q q' r r' : ℕ} {f f' g g' h h' : ℕ → ℕ}
    (hf : Monotone f) (hf' : Monotone f') (hg : Monotone g) (hg' : Monotone g')
    (hh : Monotone h) (hh' : Monotone h') (hp : p = p') (hq : q = q') (hr : r = r')
    (hm : m = m') (ef : ∀ i ≤ p, min (f i) N = min (f' i) N)
    (eg : ∀ i ≤ q, min (g i) N = min (g' i) N) (eh : ∀ i ≤ r, min (h i) N = min (h' i) N) :
    T3 X Y Z n m (X.map (gop p N f hf).op) (Y.map (gop q N g hg).op) (Z.map (gop r N h hh).op) =
      T3 X Y Z n m' (X.map (gop p' N f' hf').op) (Y.map (gop q' N g' hg').op)
        (Z.map (gop r' N h' hh').op) := by
  subst hp hq hr hm
  rw [gop_ext hf hf' ef, gop_ext hg hg' eg, gop_ext hh hh' eh]

/-- The map `C_*(X ⊗ Y) ⟶ C_*(X) ⊗ C_*(Y)`: Alexander–Whitney after `diagIso`. -/
def awD : CC (X ⊗ Y) ⟶ tensorC X Y :=
  (alternatingFaceMapComplex A).map (diagIso X Y).hom ≫ alexanderWhitneyChainMap X Y

/-- The components of `awD` are Canon's `alexanderWhitneyApp`. -/
theorem awD_f (n : ℕ) :
    (awD X Y).f n = SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y n :=
  Category.id_comp _

/-- `T` followed by `mapBifunctorMap`. -/
theorem T_mapBifunctorMap {X' Z' : SimplicialObject A} {K L : ChainComplex A ℕ} (f : CC X' ⟶ K)
    (g : CC Z' ⟶ L) (n : ℕ) {W U : A} {p q : ℕ} (a : W ⟶ X' _⦋p⦌) (c : U ⟶ Z' _⦋q⦌) :
    T X' Z' n a c ≫ (mapBifunctorMap f g (curriedTensor A) (ComplexShape.down ℕ)).f n =
      ((a ≫ f.f p) ⊗ₘ (c ≫ g.f q)) ≫ ιZ K L p q n := by
  rw [T, Category.assoc, ιZ_mapBifunctorMap, tensorHom_comp_tensorHom_assoc]

/-- The faces of `X ⊗ Y` are tensors of faces. -/
theorem tensor_map {m k : SimplexCategoryᵒᵖ} (φ : m ⟶ k) :
    (X ⊗ Y).map φ = X.map φ ⊗ₘ Y.map φ :=
  rfl

/-- A term of the left side: `(T ⊗ c) ≫ ι ≫ α = α_ ≫ T3`. -/
theorem T_tensor_assoc (n r : ℕ) {W V U : A} {q s : ℕ} (a : W ⟶ X _⦋q⦌) (b : V ⟶ Y _⦋s⦌)
    (c : U ⟶ Z _⦋r⦌) :
    (T X Y (q + s) a b ⊗ₘ c) ≫ ιZ (CC X ⊗ CC Y) (CC Z) (q + s) r n ≫
        (α_ (CC X) (CC Y) (CC Z)).hom.f n =
      (α_ W V U).hom ≫ T3 X Y Z n (s + r) a b c := by
  have e : T X Y (q + s) a b ⊗ₘ c =
      ((a ⊗ₘ b) ⊗ₘ c) ≫ (ιZ (CC X) (CC Y) q s (q + s) ▷ (CC Z).X r) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom]
    erw [Category.comp_id]
    rfl
  rw [e, Category.assoc, ιZ_associator _ _ _ q s r (q + s) n rfl]
  erw [associator_naturality_assoc]
  rw [T3, T, ← id_tensorHom]
  erw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rfl

/-- `T_tensor_assoc` at a degree `i = q + s`. -/
theorem T_tensor_assoc' (n r i : ℕ) {W V U : A} {q s : ℕ} (a : W ⟶ X _⦋q⦌) (b : V ⟶ Y _⦋s⦌)
    (c : U ⟶ Z _⦋r⦌) (h : q + s = i) :
    (T X Y i a b ⊗ₘ c) ≫ ιZ (CC X ⊗ CC Y) (CC Z) i r n ≫ (α_ (CC X) (CC Y) (CC Z)).hom.f n =
      (α_ W V U).hom ≫ T3 X Y Z n (s + r) a b c := by
  subst h
  exact T_tensor_assoc X Y Z n r a b c

/-- `awD` on a tensor of faces is `awG` at those faces. -/
theorem awD_tensor {p n : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) {U : A} {r : ℕ} (c : U ⟶ Z _⦋r⦌) :
    ((X.map f.op ⊗ₘ Y.map f.op) ≫ (awD X Y).f p) ⊗ₘ (c ≫ (𝟙 (CC Z) : CC Z ⟶ CC Z).f r) =
      awG X Y p (X.map f.op) (Y.map f.op) ⊗ₘ c := by
  have e : (X.map f.op ⊗ₘ Y.map f.op) ≫ (awD X Y).f p = awG X Y p (X.map f.op) (Y.map f.op) := by
    rw [awD_f, awApp_eq, tensor_awG, Category.comp_id, Category.comp_id]
  rw [e]
  exact congrArg (awG X Y p (X.map f.op) (Y.map f.op) ⊗ₘ ·) (Category.comp_id c)

/-- A left-side term: `(awG ⊗ c) ≫ ι ≫ α = α_ ≫ ∑ T3`. -/
theorem awG_tensor_assoc (n p r : ℕ) {W V U : A} (a : W ⟶ X _⦋p⦌) (b : V ⟶ Y _⦋p⦌)
    (c : U ⟶ Z _⦋r⦌) :
    (awG X Y p a b ⊗ₘ c) ≫ ιZ (CC X ⊗ CC Y) (CC Z) p r n ≫ (α_ (CC X) (CC Y) (CC Z)).hom.f n =
      (α_ W V U).hom ≫ ∑ q ∈ Finset.range (p + 1), T3 X Y Z n (p - q + r)
        (a ≫ X.map (front q p).op) (b ≫ Y.map (back (p - q) p).op) c := by
  rw [awG, sum_tensor, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q ≤ p := Nat.le_of_lt_succ (Finset.mem_range.1 hq)
  exact T_tensor_assoc' X Y Z n r p _ _ _ (by omega)

/-- Degree `n` of the left side of coassociativity, expanded. -/
theorem lhs_f (n : ℕ) :
    (awD (X ⊗ Y) Z).f n ≫ (awD X Y ▷ CC Z).f n ≫ (α_ (CC X) (CC Y) (CC Z)).hom.f n =
      (α_ _ _ _).hom ≫ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1),
        T3 X Y Z n (p - q + (n - p)) (X.map (front p n).op ≫ X.map (front q p).op)
          (Y.map (front p n).op ≫ Y.map (back (p - q) p).op) (Z.map (back (n - p) n).op) := by
  rw [awD_f, awApp_eq, awG]
  erw [Preadditive.sum_comp]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change T (X ⊗ Y) Z n (X.map (front p n).op ⊗ₘ Y.map (front p n).op)
    (Z.map (back (n - p) n).op) ≫ (mapBifunctorMap (awD X Y) (𝟙 (CC Z)) (curriedTensor A)
    (ComplexShape.down ℕ)).f n ≫ (α_ (CC X) (CC Y) (CC Z)).hom.f n = _
  have e1 := T_mapBifunctorMap (awD X Y) (𝟙 (CC Z)) n
    (X.map (front p n).op ⊗ₘ Y.map (front p n).op) (Z.map (back (n - p) n).op)
  have e2 := awD_tensor X Y Z (front p n) (Z.map (back (n - p) n).op)
  have e3 := awG_tensor_assoc X Y Z n p (n - p) (X.map (front p n).op) (Y.map (front p n).op)
    (Z.map (back (n - p) n).op)
  exact ((congrArg (· ≫ (α_ (CC X) (CC Y) (CC Z)).hom.f n) e1).trans
    ((Category.assoc _ _ _).trans (congrArg (· ≫ ιZ (tensorC X Y) (CC Z) p (n - p) n ≫
      (α_ (CC X) (CC Y) (CC Z)).hom.f n) e2))).trans e3

/-- `awD` of `Y ⊗ Z` on a tensor of faces, in the right factor. -/
theorem awD_tensor' {q m n : ℕ} {W : A} (a : W ⟶ X _⦋q⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    (a ≫ (𝟙 (CC X) : CC X ⟶ CC X).f q) ⊗ₘ ((Y.map g.op ⊗ₘ Z.map g.op) ≫ (awD Y Z).f m) =
      a ⊗ₘ awG Y Z m (Y.map g.op) (Z.map g.op) := by
  have e : (Y.map g.op ⊗ₘ Z.map g.op) ≫ (awD Y Z).f m = awG Y Z m (Y.map g.op) (Z.map g.op) := by
    rw [awD_f, awApp_eq, tensor_awG, Category.comp_id, Category.comp_id]
  rw [e]
  exact congrArg (· ⊗ₘ awG Y Z m (Y.map g.op) (Z.map g.op)) (Category.comp_id a)

/-- A right-side term: `(a ⊗ awG) ≫ ι = ∑ T3`. -/
theorem tensor_awG_ι (n q m : ℕ) {W V U : A} (a : W ⟶ X _⦋q⦌) (b : V ⟶ Y _⦋m⦌)
    (c : U ⟶ Z _⦋m⦌) :
    (a ⊗ₘ awG Y Z m b c) ≫ ιZ (CC X) (tensorC Y Z) q m n =
      ∑ r ∈ Finset.range (m + 1), T3 X Y Z n m a (b ≫ Y.map (front r m).op)
        (c ≫ Z.map (back (m - r) m).op) := by
  rw [awG, tensor_sum, Preadditive.sum_comp]
  rfl

/-- Degree `n` of the right side of coassociativity, expanded (without its `α_`). -/
theorem rhs_f (n : ℕ) :
    (awD X (Y ⊗ Z)).f n ≫ (CC X ◁ awD Y Z).f n =
      ∑ q ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - q + 1),
        T3 X Y Z n (n - q) (X.map (front q n).op)
          (Y.map (back (n - q) n).op ≫ Y.map (front r (n - q)).op)
          (Z.map (back (n - q) n).op ≫ Z.map (back (n - q - r) (n - q)).op) := by
  rw [awD_f, awApp_eq, awG]
  erw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  change T X (Y ⊗ Z) n (X.map (front q n).op)
    (Y.map (back (n - q) n).op ⊗ₘ Z.map (back (n - q) n).op) ≫
    (mapBifunctorMap (𝟙 (CC X)) (awD Y Z) (curriedTensor A) (ComplexShape.down ℕ)).f n = _
  have e1 := T_mapBifunctorMap (𝟙 (CC X)) (awD Y Z) n (X.map (front q n).op)
    (Y.map (back (n - q) n).op ⊗ₘ Z.map (back (n - q) n).op)
  have e2 := awD_tensor' X Y Z (X.map (front q n).op) (back (n - q) n)
  have e3 := tensor_awG_ι X Y Z n q (n - q) (X.map (front q n).op) (Y.map (back (n - q) n).op)
    (Z.map (back (n - q) n).op)
  exact e1.trans ((congrArg (· ≫ ιZ (CC X) (tensorC Y Z) q (n - q) n) e2).trans e3)

/-- The reindexing `∑_{p ≤ n} ∑_{q ≤ p} = ∑_{q ≤ n} ∑_{r ≤ n - q}` (`r = p - q`). -/
theorem reindex {M : Type} [AddCommMonoid M] (n : ℕ) (L F : ℕ → ℕ → M)
    (h : ∀ p ≤ n, ∀ q ≤ p, L p q = F q (p - q)) :
    ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (p + 1), L p q =
      ∑ q ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - q + 1), F q r := by
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
    h p (Nat.le_of_lt_succ (Finset.mem_range.1 hp)) q (Nat.le_of_lt_succ (Finset.mem_range.1 hq)),
    Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [show n + 1 - q = n - q + 1 by have := Finset.mem_range.1 hq; omega]

/-- Coassociativity of the unnormalized Alexander–Whitney map against Mathlib's associator. -/
theorem awD_coassoc :
    awD (X ⊗ Y) Z ≫ (awD X Y ▷ CC Z) ≫ (α_ (CC X) (CC Y) (CC Z)).hom =
      (alternatingFaceMapComplex A).map (α_ X Y Z).hom ≫ awD X (Y ⊗ Z) ≫ (CC X ◁ awD Y Z) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, lhs_f]
  change _ = (α_ (X _⦋n⦌) (Y _⦋n⦌) (Z _⦋n⦌)).hom ≫ _
  rw [rhs_f]
  congr 1
  refine reindex n _ _ fun p hp q hq => ?_
  simp only [front, back, map_map_gop]
  exact T3_congr X Y Z n _ _ n _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by omega) (fun i hi => by omega)
    (fun i hi => by omega)

end DGNerve.AWAssoc

end
