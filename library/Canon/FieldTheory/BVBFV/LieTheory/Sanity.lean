/-
Tests for BF theory and split Chern–Simons theory.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FurtherNotions.BVBFVTests.CotangentLie
import Canon.Lemmas.FurtherNotions.BVBFVTests.SplitGeneralLinear
import Canon.Lemmas.StatementNotions.BVBFV.ShortLoopTrace

/-!
# Tests for `BVBFV.BFLikeTheory.bf` and `BVBFV.BFLikeTheory.splitChernSimons`

* The values of `½ ⟨B, [A, A]⟩` and `⅙ (a, [a, a])` at forms with values in the Lie algebra, in
  terms of its bracket and pairing alone, so that the bases do not matter.
* BF theory of the matrices, and split Chern–Simons theory for every splitting of a Lie algebra into
  isotropic subspaces.
* For the sum of a Lie algebra and its dual, split Chern–Simons theory is BF theory.
* BF theory is unimodular exactly when the Lie algebra is, and split Chern–Simons theory exactly
  when a trace over one half of the splitting vanishes, which fails for the rows of two by two
  matrices.
-/

namespace BVBFV.LieTheory

noncomputable section

open scoped Manifold ContDiff
open Equiv (Perm)

/-- Two complementary isotropic subspaces for a non-degenerate symmetric form have dual bases. -/
theorem exists_basis_toMatrix {𝔤 : Type} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    [FiniteDimensional ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤) (hs : ∀ x y, B x y = B y x)
    (hn : B.Nondegenerate) (V W : Submodule ℝ 𝔤) (h : IsCompl V W)
    (hV : ∀ x ∈ V, ∀ y ∈ V, B x y = 0) (hW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0) :
    ∃ (m : ℕ) (e : Module.Basis (Fin m ⊕ Fin m) ℝ 𝔤),
      (∀ i, e (.inl i) ∈ V ∧ e (.inr i) ∈ W) ∧
        LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0 := by
  let b := Module.finBasis ℝ V
  let f : W →ₗ[ℝ] Module.Dual ℝ V := B.compl₁₂ W.subtype V.subtype
  have hz (x : 𝔤) (h₁ : ∀ y ∈ V, B x y = 0) (h₂ : ∀ y ∈ W, B x y = 0) : x = 0 := by
    refine hn.1 x fun y => ?_
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : y ∈ V ⊔ W)
    rw [map_add, h₁ v hv, h₂ w hw, add_zero]
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun w hw => Subtype.ext
      (hz w (fun y hy => congr($hw ⟨y, hy⟩)) fun y hy => hW _ w.2 y hy), fun φ => ?_⟩
    let x := (B.toDual hn).symm (φ ∘ₗ V.projectionOnto W h)
    have hx (y : 𝔤) : B x y = φ (V.projectionOnto W h y) :=
      LinearMap.BilinForm.apply_toDual_symm_apply _ _
    obtain ⟨v, hv, w, hw, hvw⟩ :=
      Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : x ∈ V ⊔ W)
    have hv0 : v = 0 := hz v (hV v hv) fun y hy => by
      rw [eq_sub_of_add_eq hvw, map_sub, LinearMap.sub_apply, hx, hW w hw y hy, sub_zero]
      rw [Submodule.projectionOnto_apply_of_mem_right h hy, map_zero]
    refine ⟨⟨w, hw⟩, LinearMap.ext fun y => ?_⟩
    rw [hv0, zero_add] at hvw
    subst hvw
    exact (hx y).trans (by rw [Submodule.projectionOnto_apply_left])
  let c := b.dualBasis.map (LinearEquiv.ofBijective f hf).symm
  have hc (i j) : B (c i) (b j) = if i = j then 1 else 0 := by
    have : f (c i) = b.dualBasis i := (LinearEquiv.ofBijective f hf).apply_symm_apply _
    refine (congr($this (b j))).trans ?_
    simp [Finsupp.single_apply, eq_comm]
  refine ⟨_, (b.prod c).map (V.prodEquivOfIsCompl W h), fun i => ?_, ?_⟩
  · simp
  · ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rcases i with i | i <;> rcases j with j | j
    · simpa using hV _ (b i).2 _ (b j).2
    · simpa [Matrix.one_apply, hs (b i), eq_comm] using hc j i
    · simpa [Matrix.one_apply] using hc i j
    · simpa using hW _ (c i).2 _ (c j).2

section Wedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A constant comes out of a product. -/
theorem wedgeValue_constant (c : ℝ) (l : List (HomForm V)) {N : ℕ} (w : Fin N → V) :
    wedgeValue (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) c⟩ :: l) w =
      c * wedgeValue l w := by
  by_cases hN : degreeSum l = N
  · subst hN
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue l (degreeSum l)
    rw [wedgeValue_cons _ l rfl (Nat.zero_add _), Finset.sum_congr rfl fun σ _ => show _ =
      c * wedgeValue l w by
        let ρ := (finCongr (Nat.zero_add (degreeSum l))).permCongr σ
        rw [ContinuousAlternatingMap.constOfIsEmpty_apply, show
          w ∘ Fin.cast (Nat.zero_add _) ∘ σ ∘ Fin.natAdd 0 = w ∘ ρ by funext i; simp [ρ],
          ← hΩ, ← hΩ, Ω.map_perm, show Perm.sign ρ = Perm.sign σ from Equiv.Perm.sign_permCongr _ _,
          Units.smul_def, zsmul_eq_mul]
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h],
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp [Nat.factorial_ne_zero]
  · rw [wedgeValue_of_degree_ne _ hN w, mul_zero,
      wedgeValue_of_degree_ne _ (show degreeSum (_ :: l) ≠ N by simpa [degreeSum] using hN) w]

variable [FiniteDimensional ℝ V]

/-- A linear functional as a form of degree one. -/
def oneForm (f : V →ₗ[ℝ] ℝ) : HomForm V :=
  ⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ 0 (LinearMap.toContinuousLinearMap f)⟩

theorem wedgeValue_oneForm (f : V →ₗ[ℝ] ℝ) (v : Fin 1 → V) :
    wedgeValue [oneForm f] v = f (v 0) := by
  have h : wedgeValue [oneForm f] v =
      ((Nat.factorial 1 : ℝ) * Nat.factorial 0)⁻¹ *
        ∑ σ : Perm (Fin 1), ((Perm.sign σ : ℤ) : ℝ) * (f (v (σ 0)) * 1) :=
    (wedgeValue_cons (oneForm f) [] (d := 0) (N := 1) rfl rfl v).trans (congrArg (_ * ·)
      (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
        (congrArg (_ * ·) ((wedgeValue_nil _).trans (if_pos rfl)))))
  rw [h]
  simp

theorem wedgeValue_oneForm_oneForm (f g : V →ₗ[ℝ] ℝ) (v : Fin 2 → V) :
    wedgeValue [oneForm f, oneForm g] v = f (v 0) * g (v 1) - f (v 1) * g (v 0) := by
  have h : wedgeValue [oneForm f, oneForm g] v =
      ((Nat.factorial 1 : ℝ) * Nat.factorial 1)⁻¹ *
        ∑ σ : Perm (Fin 2), ((Perm.sign σ : ℤ) : ℝ) * (f (v (σ 0)) * g (v (σ 1))) :=
    (wedgeValue_cons (oneForm f) [oneForm g] (d := 1) (N := 2) rfl rfl v).trans (congrArg (_ * ·)
      (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
        (congrArg (_ * ·) (wedgeValue_oneForm _ _))))
  rw [h, show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

end Wedge

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type}

/-- The value of the polynomial `V(A, B)` of a theory at the point `x`, with the forms `φ` for the
fields. -/
def valueAt {k : ι → ℤ} (V : BFLikeTheory n M k) (x : M)
    (φ : ι ⊕ ι → HomForm (EuclideanSpace ℝ (Fin (n + 1))))
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ t, wedgeValue (V.coeffAt t x :: List.ofFn fun p => φ (V.field t p)) v

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]

/-- A functional of a bracket, in a basis. -/
theorem map_lie_eq_sum (b : Module.Basis ι ℝ 𝔤) (f : 𝔤 →ₗ[ℝ] ℝ) (u w : 𝔤) :
    f ⁅u, w⁆ = ∑ j, ∑ k, f ⁅b j, b k⁆ * (b.coord j u * b.coord k w) := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr w, sum_lie_sum]
  simp only [map_sum, smul_lie, lie_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The interaction of BF theory is `½ ⟨B, [A, A]⟩`**, for a one-form `A` with values in the Lie
algebra and a form `B` of degree `d - 2` with values in its dual. -/
theorem valueAt_bf {m : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) M] [IsManifold (𝓡∂ (m + 1 + 1)) ∞ M]
    (b : Module.Basis ι ℝ 𝔤) (A : EuclideanSpace ℝ (Fin (m + 2)) →ₗ[ℝ] 𝔤)
    (B : 𝔤 →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) [⋀^Fin m]→L[ℝ] ℝ) (x : M)
    (v : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2))) :
    valueAt (BFLikeTheory.bf (m + 1) M b) x
        (Sum.elim (fun i => oneForm (b.coord i ∘ₗ A)) fun i => ⟨m, B (b i)⟩) v =
      (2 * m.factorial : ℝ)⁻¹ * ∑ σ : Perm (Fin (m + 2)), ((Perm.sign σ : ℤ) : ℝ) *
        B ⁅A (v (σ (Fin.natAdd m 0))), A (v (σ (Fin.natAdd m 1)))⁆ (v ∘ σ ∘ Fin.castAdd 2) := by
  have h₁ (a j k : ι) : wedgeValue ((BFLikeTheory.bf (m + 1) M b).coeffAt (a, j, k) x ::
      List.ofFn fun p => Sum.elim (fun i => oneForm (b.coord i ∘ₗ A)) (fun i => ⟨m, B (b i)⟩)
        ((BFLikeTheory.bf (m + 1) M b).field (a, j, k) p)) v =
      (m.factorial * Nat.factorial 2 : ℝ)⁻¹ * ∑ σ : Perm (Fin (m + 2)), ((Perm.sign σ : ℤ) : ℝ) *
        (B (b a) (v ∘ σ ∘ Fin.castAdd 2) * (2⁻¹ * b.coord a ⁅b j, b k⁆ *
          (b.coord j (A (v (σ (Fin.natAdd m 0)))) * b.coord k (A (v (σ (Fin.natAdd m 1)))) -
            b.coord j (A (v (σ (Fin.natAdd m 1)))) * b.coord k (A (v (σ (Fin.natAdd m 0))))))) := by
    refine (wedgeValue_constant _ _ _).trans ?_
    refine (congrArg (_ * ·) ((wedgeValue_cons ⟨m, B (b a)⟩ [oneForm (b.coord j ∘ₗ A),
      oneForm (b.coord k ∘ₗ A)] (d := 2) rfl rfl v).trans (congrArg (_ * ·)
      (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
        (congrArg (_ * ·) (wedgeValue_oneForm_oneForm _ _ _)))))).trans ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => ?_)
    rw [mul_left_comm, mul_left_comm (2⁻¹ * _)]
    rfl
  have h₂ (u w : 𝔤) (a : ι) : ∑ j, ∑ k, 2⁻¹ * b.coord a ⁅b j, b k⁆ *
      (b.coord j u * b.coord k w - b.coord j w * b.coord k u) = b.coord a ⁅u, w⁆ := by
    simp only [mul_assoc, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_lie_eq_sum]
    rw [← lie_skew, map_neg]
    ring
  have h₃ (z : 𝔤) (u : Fin m → EuclideanSpace ℝ (Fin (m + 2))) :
      ∑ a, B (b a) u * b.coord a z = B z u := by
    conv_rhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, mul_comm]
  refine ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ =>
    (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => h₁ a j k))).trans ?_
  rw [mul_comm (2 : ℝ), show (Nat.factorial 2 : ℝ) = 2 by norm_num]
  simp only [Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun j _ =>
    Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [← Finset.mul_sum, h₂, h₃]

/-- The pairing is symmetric. -/
theorem comm_of_toMatrix [DecidableEq ι] {B : LinearMap.BilinForm ℝ 𝔤}
    {e : Module.Basis (ι ⊕ ι) ℝ 𝔤}
    (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0) (u v : 𝔤) :
    B u v = B v u := by
  refine LinearMap.BilinForm.isSymm_def.1 ((LinearMap.BilinForm.isSymm_iff_basis e).2
    fun i j => ?_) u v
  rw [← LinearMap.BilinForm.toMatrix_apply, ← LinearMap.BilinForm.toMatrix_apply, he]
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, eq_comm]

/-- **The interaction of split Chern–Simons theory is `⅙ (a, [a, a])`**, for a one-form `a` with
values in the Lie algebra. -/
theorem valueAt_splitChernSimons {M : Type} [TopologicalSpace M] [DecidableEq ι]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
    (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0)
    (a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] 𝔤) (x : M) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    valueAt (BFLikeTheory.splitChernSimons M B e hB he) x (fun z => oneForm (e.coord z ∘ₗ a)) v =
      B (a (v 0)) ⁅a (v 1), a (v 2)⁆ := by
  have h₁ (p q r : ι ⊕ ι) : wedgeValue
      ((BFLikeTheory.splitChernSimons M B e hB he).coeffAt (p, q, r) x :: List.ofFn fun i =>
        oneForm (e.coord ((BFLikeTheory.splitChernSimons M B e hB he).field (p, q, r) i) ∘ₗ a)) v =
      12⁻¹ * ∑ σ : Perm (Fin 3), ((Perm.sign σ : ℤ) : ℝ) * (e.coord p (a (v (σ 0))) *
        (B (e p) ⁅e q, e r⁆ * (e.coord q (a (v (σ 1))) * e.coord r (a (v (σ 2))) -
          e.coord q (a (v (σ 2))) * e.coord r (a (v (σ 1)))))) := by
    refine (wedgeValue_constant _ _ _).trans ?_
    refine (congrArg (_ * ·) ((wedgeValue_cons (oneForm (e.coord p ∘ₗ a))
      [oneForm (e.coord q ∘ₗ a), oneForm (e.coord r ∘ₗ a)] (d := 2) (N := 3) rfl rfl v).trans
      (congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
        (congrArg (_ * ·) (wedgeValue_oneForm_oneForm _ _ _)))))).trans ?_
    rw [mul_left_comm, mul_assoc, ← mul_assoc _ (6⁻¹ : ℝ), Finset.mul_sum]
    refine congr_arg₂ (· * ·) (by norm_num [oneForm]) (Finset.sum_congr rfl fun σ _ => ?_)
    rw [mul_left_comm, mul_left_comm (B _ _)]
    rfl
  have h₂ (p : ι ⊕ ι) (v w : 𝔤) : ∑ q, ∑ r, B (e p) ⁅e q, e r⁆ *
      (e.coord q v * e.coord r w - e.coord q w * e.coord r v) = 2 * B (e p) ⁅v, w⁆ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← map_lie_eq_sum]
    rw [← lie_skew, map_neg]
    ring
  have h₃ (u z : 𝔤) : ∑ p, e.coord p u * (2 * B (e p) z) = 2 * B u z := by
    conv_rhs => rw [← e.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Finset.mul_sum, mul_left_comm]
  have hs := comm_of_toMatrix he
  have hi (u v w : 𝔤) : B ⁅u, v⁆ w = B u ⁅v, w⁆ := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg]
  have h₄ (σ : Perm (Fin 3)) : ((Perm.sign σ : ℤ) : ℝ) *
      (2 * B (a (v (σ 0))) ⁅a (v (σ 1)), a (v (σ 2))⁆) = 2 * B (a (v 0)) ⁅a (v 1), a (v 2)⁆ := by
    have h₅ (u v w : 𝔤) : B v ⁅u, w⁆ = -B u ⁅v, w⁆ := by
      rw [hs, hi, ← lie_skew, map_neg, hs, hi]
    have h₆ (u v w : 𝔤) : B u ⁅w, v⁆ = -B u ⁅v, w⁆ := by rw [← lie_skew, map_neg]
    have hσ := (by decide : ∀ σ : Perm (Fin 3), (Perm.sign σ = 1 ∧
      (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∨ σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∨ σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1)) ∨
      (Perm.sign σ = -1 ∧
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∨ σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∨ σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0))) σ
    rcases hσ with ⟨h, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩ |
      ⟨h, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩ <;> rw [h, h0, h1, h2]
    all_goals
      push_cast
      linarith [h₅ (a (v 0)) (a (v 1)) (a (v 2)), h₅ (a (v 0)) (a (v 2)) (a (v 1)),
        h₅ (a (v 1)) (a (v 2)) (a (v 0)), h₆ (a (v 0)) (a (v 1)) (a (v 2)),
        h₆ (a (v 1)) (a (v 0)) (a (v 2))]
  refine ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun p _ =>
    (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => h₁ p q r))).trans ?_
  simp only [Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun p _ => (Finset.sum_congr rfl fun q _ =>
    Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm).trans ?_
  simp only [← Finset.mul_sum, h₂, h₃, h₄]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]
  ring

/-- **Every splitting is covered**: for an invariant non-degenerate symmetric pairing and two
complementary isotropic subspaces there is a split Chern–Simons theory whose fields `A` and `B` have
values in them, with the interaction `⅙ (a, [a, a])`. -/
theorem exists_splitChernSimons {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    [FiniteDimensional ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤) (hB : B.lieInvariant 𝔤)
    (hs : ∀ x y, B x y = B y x) (hn : B.Nondegenerate) (V W : Submodule ℝ 𝔤) (h : IsCompl V W)
    (hV : ∀ x ∈ V, ∀ y ∈ V, B x y = 0) (hW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0) :
    ∃ (m : ℕ) (e : Module.Basis (Fin m ⊕ Fin m) ℝ 𝔤)
      (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0),
      (∀ i, e (.inl i) ∈ V ∧ e (.inr i) ∈ W) ∧
        ∀ (a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] 𝔤) (x : M) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)),
          valueAt (BFLikeTheory.splitChernSimons M B e hB he) x
            (fun z => oneForm (e.coord z ∘ₗ a)) v = B (a (v 0)) ⁅a (v 1), a (v 2)⁆ := by
  obtain ⟨m, e, he, h'⟩ := exists_basis_toMatrix B hs hn V W h hV hW
  exact ⟨m, e, h', he, valueAt_splitChernSimons B e hB h'⟩

section Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (1 + 1)) M]
  [IsManifold (𝓡∂ (1 + 1)) ∞ M]

/-- **BF theory on a surface**: for a one-form `A` with values in the Lie algebra and a functional
`β` on it, `½ ⟨β, [A, A]⟩` is the two-form `β ([A u, A w])`. -/
theorem valueAt_bf_surface (b : Module.Basis ι ℝ 𝔤) (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] 𝔤)
    (β : Module.Dual ℝ 𝔤) (x : M) (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    valueAt (BFLikeTheory.bf 1 M b) x (Sum.elim (fun i => oneForm (b.coord i ∘ₗ A)) fun i =>
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (β (b i))⟩) v =
        β ⁅A (v 0), A (v 1)⁆ := by
  let B : 𝔤 →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) [⋀^Fin 0]→L[ℝ] ℝ :=
    { toFun := fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (β z)
      map_add' := fun y z => by ext; simp
      map_smul' := fun c z => by ext; simp }
  refine (valueAt_bf b A B x v).trans ?_
  rw [show (Finset.univ : Finset (Perm (Fin (0 + 2)))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  simp only [B]
  simp
  rw [← lie_skew (A (v 1)), map_neg]
  ring

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **BF theory of the matrices**: with the matrix `X` for the field `B`, which pairs by the trace,
the value is `tr (X (A u A w - A w A u))`. -/
theorem valueAt_bf_matrix {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ)
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (x : M)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    valueAt (BFLikeTheory.bf 1 M (Matrix.stdBasis ℝ (Fin N) (Fin N))) x
      (Sum.elim (fun i => oneForm ((Matrix.stdBasis ℝ (Fin N) (Fin N)).coord i ∘ₗ A)) fun i =>
        ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0)
          (X * Matrix.stdBasis ℝ (Fin N) (Fin N) i).trace⟩) v =
        (X * (A (v 0) * A (v 1) - A (v 1) * A (v 0))).trace :=
  valueAt_bf_surface (Matrix.stdBasis ℝ (Fin N) (Fin N)) A
    (Matrix.traceLinearMap (Fin N) ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ X) x v

end Surface

section Unimodular

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [Nonempty M]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Nonempty M] in
/-- In BF theory the short loop puts the trace of the adjoint representation, up to a sign. -/
theorem loopCoefficient_interaction_bf [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤) (m : ι) (x : M) :
    (Interaction.bf n M b).loopCoefficient [Sum.inl m] x ![] =
      (-1) ^ n * ∑ i, b.repr ⁅b m, b i⁆ i := by
  have hw (c : ℝ) : wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) c⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))] ![] =
        c := (wedgeValue_constant c [] _).trans (by rw [wedgeValue_nil, if_pos rfl, mul_one])
  have hc : ∀ a b : Fin 3, a ≠ b → Fintype.card {p : Fin 3 // ¬p = a ∧ ¬p = b} = 1 := by decide
  have hn : (-1 : ℝ) ^ ((n : ℤ) - 1).natAbs = -(-1) ^ n := by
    cases n with
    | zero => norm_num
    | succ k => simp [pow_succ]
  have hb (i : ι) : b.repr ⁅b i, b m⁆ i = -b.repr ⁅b m, b i⁆ i := by
    rw [← lie_skew, map_neg, Finsupp.neg_apply]
  change ∑ i : ι, ∑ t : ι × ι × ι, ∑ a : Fin 3, ∑ c : Fin 3,
    ∑ σ : {p : Fin 3 // p ≠ a ∧ p ≠ c} → Fin 1, _ = _
  simp only [Interaction.coeffAt, Interaction.bf, constantForm, hw, Fin.sum_univ_three]
  simp [Fintype.sum_prod_type, ite_and, Subtype.forall, Fin.forall_fin_succ, List.finRange,
    fieldDegree, hc, Finset.sum_add_distrib, sortingSign, sortingParity, hn, hb, Finset.mul_sum]
  exact Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun i _ => by ring)

/-- **BF theory is unimodular exactly when the Lie algebra is**, that is, when all traces of its
adjoint representation vanish. -/
theorem isUnimodular_bf_iff (b : Module.Basis ι ℝ 𝔤) : (BFLikeTheory.bf n M b).IsUnimodular ↔
    ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0 := by
  classical
  rw [← BFLikeTheory.isUnimodular_toInteraction]
  refine ⟨fun h u => ?_, isUnimodular_bf b⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hm (m : ι) : LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 (b m)) = 0 := by
    have := (loopCoefficient_interaction_bf b m x).symm.trans (h [Sum.inl m] x 0 ![])
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simpa [Matrix.trace, LinearMap.toMatrix_apply] using this
  have h₀ : LinearMap.trace ℝ 𝔤 ∘ₗ (LieAlgebra.ad ℝ 𝔤 : 𝔤 →ₗ[ℝ] Module.End ℝ 𝔤) = 0 :=
    b.ext fun m => hm m
  exact congr($h₀ u)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [Nonempty M] [DecidableEq ι]

/-- The trace in question, in terms of the pairing. -/
theorem trace_ad_comp {B : LinearMap.BilinForm ℝ 𝔤} {e : Module.Basis (ι ⊕ ι) ℝ 𝔤}
    (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0) (z : 𝔤) :
    LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 z ∘ₗ e.constr ℝ (Sum.elim (fun i => e (Sum.inl i)) 0)) =
      ∑ i, B ⁅z, e (Sum.inl i)⁆ (e (Sum.inr i)) := by
  have hr (v : 𝔤) (i : ι) : e.repr v (Sum.inl i) = B v (e (Sum.inr i)) := by
    conv_rhs => rw [← e.sum_repr v, LinearMap.BilinForm.sum_left, Fintype.sum_sum_type]
    simp [← LinearMap.BilinForm.toMatrix_apply, he, Matrix.one_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Fintype.sum_sum_type, hr]

/-- **Split Chern–Simons theory is unimodular** exactly when the adjoint representation, composed
with the projection to the first summand of the splitting, has trace zero. -/
theorem isUnimodular_splitChernSimons_iff (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hB : B.lieInvariant 𝔤)
    (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0) :
    (BFLikeTheory.splitChernSimons M B e hB he).IsUnimodular ↔
      ∀ z : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 z ∘ₗ
        e.constr ℝ (Sum.elim (fun i => e (Sum.inl i)) 0)) = 0 := by
  have hs := comm_of_toMatrix he
  have hi (u v w : 𝔤) : B ⁅u, v⁆ w = B u ⁅v, w⁆ := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg]
  have he' (i j : ι ⊕ ι) : B (e i) (e j) = Matrix.fromBlocks (0 : Matrix ι ι ℝ) 1 1 0 i j := by
    rw [← he, LinearMap.BilinForm.toMatrix_apply]
  rw [← BFLikeTheory.isUnimodular_toInteraction]
  refine ⟨fun h z => ?_, QuantisationTheory.BVBFV.isUnimodular_splitChernSimons B e
    (fun x y z => ⟨hs x y, hi x y z⟩) fun i j => ⟨by simp [he'], by simp [he'],
      by simp [he', Matrix.one_apply]⟩⟩
  rw [trace_ad_comp he, ← StatementNotions.BVBFV.sum_bilin_lie_eq_zero_of_isUnimodular B e
    (fun x y z => ⟨hs x y, hi x y z⟩) h z]
  exact Finset.sum_congr rfl fun i _ => by rw [hi, hs, hi]

end Unimodular

section Examples

open FurtherNotions.BVBFVTests

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M]

open Cotangent in
/-- The sum of a Lie algebra and its dual has an invariant pairing, and a basis of the Lie algebra
with the dual basis is adapted to it. -/
theorem cotangent_lieInvariant [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤) :
    (pairing 𝔤).lieInvariant (Cotangent 𝔤) ∧
      LinearMap.BilinForm.toMatrix (basis b) (pairing 𝔤) = Matrix.fromBlocks 0 1 1 0 := by
  refine ⟨fun x y z => ?_, ?_⟩
  · rw [← lie_skew, map_neg, LinearMap.neg_apply, pairing_lie]
  · ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [pairing_inl_inl, pairing_inr_inr, pairing_inl_inr, Matrix.one_apply]
    rw [pairing_comm, pairing_inl_inr]
    simp [eq_comm]

open Cotangent in
/-- **For the sum of a Lie algebra and its dual, split Chern–Simons theory is BF theory**: both
polynomials have the same value at anticommuting `A^i = θ (inl i)` and `B_i = θ (inr i)`. -/
theorem splitChernSimons_eq_bf [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤) {R : Type} [Ring R]
    [Algebra ℝ R] (θ : ι ⊕ ι → R) (hθ : ∀ p q, θ p * θ q = -(θ q * θ p)) (x : M)
    (v : Fin 0 → TangentSpace (𝓡∂ (2 + 1)) x) :
    let V := BFLikeTheory.splitChernSimons M (pairing 𝔤) (basis b) (cotangent_lieInvariant b).1
      (cotangent_lieInvariant b).2
    let W := BFLikeTheory.bf 2 M b
    ∑ t, V.coeff t x v • (List.ofFn fun i => θ (V.field t i)).prod =
      ∑ t, W.coeff t x v • (List.ofFn fun i => θ (W.field t i)).prod :=
  (Finset.sum_congr rfl fun _ _ => rfl).trans
    ((polynomial_splitChernSimons b θ hθ x).trans (Finset.sum_congr rfl fun _ _ => rfl))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The pairing of the two by two matrices is invariant, and the basis of the two rows is adapted to
it. -/
theorem rowForm_lieInvariant : rowForm.lieInvariant (Matrix (Fin 2) (Fin 2) ℝ) ∧
    LinearMap.BilinForm.toMatrix rowBasis rowForm = Matrix.fromBlocks 0 1 1 0 := by
  refine ⟨fun x y z => ?_, ?_⟩
  · rw [← lie_skew, map_neg, LinearMap.neg_apply, rowForm_lie]
  · ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, rowForm_apply, rowBasis_apply, rowBasis_apply]
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace_fin_two]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Two by two matrices** with the pairing `tr (x y) - tr x tr y`, split into their rows: in split
Chern–Simons theory `A⁰ A¹ B₁` has the coefficient `1/6`, and the theory is not unimodular. -/
theorem exists_splitChernSimons_matrices [Nonempty M] :
    ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (e : Module.Basis (Fin 2 ⊕ Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (hB : B.lieInvariant (Matrix (Fin 2) (Fin 2) ℝ))
      (he : LinearMap.BilinForm.toMatrix e B = Matrix.fromBlocks 0 1 1 0),
      (∀ x y, B x y = (x * y).trace - x.trace * y.trace) ∧
        (∀ c, e c =
          Sum.elim ![!![1, 0; 0, 0], !![0, 1; 0, 0]] ![!![0, 0; 0, -1], !![0, 0; 1, 0]] c) ∧
        (BFLikeTheory.splitChernSimons M B e hB he).coeff (.inl 0, .inl 1, .inr 1) =
          constantForm 6⁻¹ ∧
        ¬ (BFLikeTheory.splitChernSimons M B e hB he).IsUnimodular := by
  refine ⟨rowForm, rowBasis, rowForm_lieInvariant.1, rowForm_lieInvariant.2, rowForm_apply,
    rowBasis_apply, coeff_rowBasis, fun h => ?_⟩
  have := (isUnimodular_splitChernSimons_iff _ _ _ _).1 h !![1, 0; 0, 0]
  rw [trace_ad_comp rowForm_lieInvariant.2] at this
  simp [rowForm_apply, rowBasis_apply, Matrix.trace_fin_two, Ring.lie_def] at this

end Examples

end

end BVBFV.LieTheory
