/-
Order-preserving maps and elementary tensors of chains of simplicial sets.
-/
import Canon.AlgebraicTopology.SingularHomology.CrossProduct

/-!
# Elementary tensors of simplicial chains

Simplicial operators are given by monotone functions on the natural numbers, and the differential
of an elementary tensor is written through them.

## Main definitions

* `ChainFactorization.EilenbergZilber.gop`: the operator of a monotone function.
* `ChainFactorization.EilenbergZilber.T`: the elementary tensor of two simplices.

## Main results

* `ChainFactorization.EilenbergZilber.T_D`: the boundary of an elementary tensor.
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite
open scoped TensorProduct

universe u

noncomputable section

namespace ChainFactorization.EilenbergZilber

/-- The order-preserving map `⦋m⦌ ⟶ ⦋k⦌`, `i ↦ min (f i) k`, of a monotone `f : ℕ → ℕ`. -/
def gop (m k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) : ⦋m⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨min (f i) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
    fun _ _ h => Fin.mk_le_mk.2 (min_le_min_right _ (hf (Fin.le_iff_val_le_val.1 h)))⟩

/-- The values of an operator. -/
theorem gop_apply (m k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (i : Fin (m + 1)) :
    ((gop m k f hf).toOrderHom i : ℕ) = min (f i) k := rfl

/-- Operators of functions that agree on the vertices are equal. -/
theorem gop_ext {m k : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ i ≤ m, min (f i) k = min (g i) k) : gop m k f hf = gop m k g hg := by
  ext i
  exact h i (Nat.le_of_lt_succ i.isLt)

/-- A composite of operators is the operator of the clipped composite. -/
theorem gop_comp {m k l : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) :
    gop m k f hf ≫ gop k l g hg =
      gop m l (fun x => g (min (f x) k)) (fun _ _ h => hg (min_le_min_right _ (hf h))) := rfl

/-- The identity function gives the identity operator. -/
theorem gop_id (m : ℕ) : gop m m (fun x => x) monotone_id = 𝟙 _ := by
  ext i
  exact Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)

/-- Skipping a vertex is monotone. -/
theorem skip_mono (i : ℕ) : Monotone fun x : ℕ => if x < i then x else x + 1 := by
  intro a b h
  dsimp only
  split_ifs <;> omega

/-- A coface is the operator of skipping a vertex. -/
theorem δ_eq_gop {n : ℕ} (i : Fin (n + 2)) :
    SimplexCategory.δ i = gop n (n + 1) (fun x => if x < i then x else x + 1) (skip_mono i) := by
  ext j
  rw [gop_apply]
  simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp [Fin.lt_def] at * <;> omega

variable (R : Type u) [CommRing R]

/-- The elementary tensor `a ⊗ b` placed in degree `n` of `C_*K ⊗ C_*L` (zero unless
`deg a + deg b = n`). -/
def T {K L : SSet.{u}} (n : ℕ) {p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) :
    ModuleCat.of R R ⟶ (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).X n :=
  (λ_ (ModuleCat.of R R)).inv ≫ (K.ιChainComplex a ⊗ₘ L.ιChainComplex b) ≫
    HomologicalComplex.ιMapBifunctorOrZero (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R)) (curriedTensor _) (ComplexShape.down ℕ) p q n

variable {R}

/-- An elementary tensor outside its degree vanishes. -/
theorem T_eq_zero {K L : SSet.{u}} (n : ℕ) {p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (h : p + q ≠ n) :
    T R n a b = 0 := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, comp_zero, comp_zero]

/-- `(∑ cᵢ • fᵢ) ⊗ g = ∑ cᵢ • (fᵢ ⊗ g)`. -/
theorem zsmul_sum_tensor {A B P Q : ModuleCat.{u} R} {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (A ⟶ B)) (g : P ⟶ Q) :
    (∑ i ∈ s, c i • f i) ⊗ₘ g = ∑ i ∈ s, c i • (f i ⊗ₘ g) := by
  rw [sum_tensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_def, tensorHom_def, ← Preadditive.zsmul_comp]
  congr 1
  exact ((tensoringRight (ModuleCat.{u} R)).obj P).map_zsmul

/-- A tensor with an integral combination on the right is the combination of the tensors. -/
theorem tensor_zsmul_sum {A B P Q : ModuleCat.{u} R} {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (A ⟶ B)) (g : P ⟶ Q) :
    g ⊗ₘ (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • (g ⊗ₘ f i) := by
  rw [tensor_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_def', tensorHom_def', ← Preadditive.zsmul_comp]
  congr 1
  exact ((tensoringLeft (ModuleCat.{u} R)).obj P).map_zsmul

/-- The differential of a chain complex of a simplicial set on an elementary chain, with the
faces written as `gop`. -/
theorem ι_d_gop (K : SSet.{u}) {p : ℕ} (a : K _⦋p + 1⦌) :
    K.ιChainComplex (R := ModuleCat.of R R) a ≫ (K.chainComplex (ModuleCat.of R R)).d (p + 1) p =
      ∑ i ∈ Finset.range (p + 2), ((-1 : ℤ) ^ i) •
        K.ιChainComplex (R := ModuleCat.of R R) (K.map (gop p (p + 1) _ (skip_mono i)).op a) := by
  rw [SSet.ιChainComplex_d, ← Fin.sum_univ_eq_sum_range
    (fun i => ((-1 : ℤ) ^ i) •
      K.ιChainComplex (R := ModuleCat.of R R) (K.map (gop p (p + 1) _ (skip_mono i)).op a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimplicialObject.δ, δ_eq_gop]

/-- The boundary of an elementary tensor, by the Leibniz rule. -/
theorem T_D {K L : SSet.{u}} (k : ℕ) {p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (h : p + q = k + 1) :
    T R (k + 1) a b ≫ (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).d (k + 1) k =
    ∑ i ∈ Finset.range (p + 1),
      ((-1 : ℤ) ^ i) • T R k (K.map (gop (p - 1) p _ (skip_mono i)).op a) b +
      ((-1 : ℤ) ^ p) • ∑ j ∈ Finset.range (q + 1), ((-1 : ℤ) ^ j) •
        T R k a (L.map (gop (q - 1) q _ (skip_mono j)).op b) := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ h,
    HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add]
  simp only [Category.assoc, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂]
  congr 1
  · rcases p with _ | p
    · rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp), comp_zero, comp_zero,
        Finset.sum_range_one, T_eq_zero _ _ _ (by omega), smul_zero]
    · rw [HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ (show (ComplexShape.down ℕ).Rel (p + 1) p
        from rfl)]
      have e : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (p + 1, q) = 1 := rfl
      rw [e, one_smul, curriedTensor_map_app, ← tensorHom_id, ← Category.assoc (_ ⊗ₘ _),
        tensorHom_comp_tensorHom, Category.comp_id, ι_d_gop, zsmul_sum_tensor,
        Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      rfl
  · rcases q with _ | q
    · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp), comp_zero, comp_zero,
        Finset.sum_range_one, T_eq_zero _ _ _ (by omega), smul_zero, smul_zero]
    · rw [HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ (show (ComplexShape.down ℕ).Rel (q + 1) q
        from rfl)]
      have e : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (p, q + 1) = (-1 : ℤˣ) ^ p := rfl
      rw [e, Units.smul_def, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      rw [curriedTensor_obj_map, ← id_tensorHom, ← Category.assoc (_ ⊗ₘ _),
        tensorHom_comp_tensorHom]
      erw [Category.comp_id]
      rw [ι_d_gop, tensor_zsmul_sum,
        Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      rfl

/-- Two operators compose. -/
theorem map_map_gop (K : SSet.{u}) {a b c : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (s : K _⦋c⦌) : K.map (gop a b g hg).op (K.map (gop b c f hf).op s) =
      K.map (gop a c (fun x => f (min (g x) b)) (fun _ _ h => hf (min_le_min_right _ (hg h)))).op
        s := by
  rw [← gop_comp, op_comp, Functor.map_comp_apply]

end ChainFactorization.EilenbergZilber

end
