import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley
import Canon.RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Topology.Order.IntermediateValue

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace ChevalleySanity

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `ℚ` with the discrete topology: a discrete one-dimensional (abelian) Lie algebra. -/
def DiscreteLine : Type := ℚ

instance : Field DiscreteLine := inferInstanceAs (Field ℚ)
instance : TopologicalSpace DiscreteLine := ⊥
instance : DiscreteTopology DiscreteLine := ⟨rfl⟩

/-- The constant family `x ↦ DiscreteLine` over the one-point curve. -/
abbrev lineFamily : PUnit.{1} → Type := fun _ => DiscreteLine

/-- The degree-one cochain `v ↦ v₀(x)` on `∏_{y ∈ S} 𝔩_y`. -/
def pointCochain (S : Finset PUnit.{1}) (x : ↥S) : chevalleyCochains DiscreteLine lineFamily S 1 :=
  ⟨AlternatingMap.ofSubsingleton (R := DiscreteLine) (M := ∀ y : ↥S, lineFamily y)
    (N := DiscreteLine) (ι := Fin 1) 0 (LinearMap.proj x),
    show IsLocallyConstant _ from IsLocallyConstant.of_discrete _⟩

/-- The commutator bracket of `ℝ` is continuous. -/
instance : ContinuousLieBracket ℝ :=
  ⟨show Continuous fun p : ℝ × ℝ => p.1 * p.2 - p.2 * p.1 from
    (continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst)⟩

/-- `𝔤𝔩₂(ℝ)` with its Euclidean topology has a continuous commutator bracket: a non-abelian
topological Lie algebra. -/
theorem continuousLieBracket_gl2 : ContinuousLieBracket (Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨show Continuous fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ =>
      p.1 * p.2 - p.2 * p.1 from
    (continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst)⟩

/-- `𝔤𝔩₂(ℝ)` is not abelian: `⁅E₁₂, E₂₁⁆ ≠ 0`. -/
theorem gl2_lie_ne_zero : ∃ a b : Matrix (Fin 2) (Fin 2) ℝ, ⁅a, b⁆ ≠ 0 :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h => by
    have := congrFun (congrFun h 0) 0
    simp only [Matrix.single, Fin.isValue, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.of_apply, true_and, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, one_ne_zero, false_and, and_false, Finset.sum_const_zero,
      sub_zero, Matrix.zero_apply] at this⟩

section General

variable {k : Type u} [CommRing k] {P : Type u} (𝔩 : P → Type u) [∀ x, LieRing (𝔩 x)]
  [∀ x, LieAlgebra k (𝔩 x)] [∀ x, TopologicalSpace (𝔩 x)] [∀ x, IsTopologicalAddGroup (𝔩 x)]
  [∀ x, ContinuousLieBracket (𝔩 x)]

/-- Unit: `Ω(L)_∅ = k`, so it vanishes in positive degrees. -/
theorem chevalleyFactorizationAlgebra_empty_subsingleton (m : ℕ) :
    Subsingleton (((chevalleyFactorizationAlgebra k 𝔩).piece (m + 1)).obj ∅) := by
  show Subsingleton (chevalleyCochains k 𝔩 ∅ (m + 1))
  have : IsEmpty (↥(∅ : Finset P)) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  refine ⟨fun a b => Subtype.ext (AlternatingMap.ext fun v => ?_)⟩
  rw [Subsingleton.elim v 0, a.1.map_zero, b.1.map_zero]

/-- `C^chev(L)_0 = k`: the `0`-truncation vanishes in positive degrees. -/
theorem truncatedChevalleyFactorizationAlgebra_zero_subsingleton (S : Finset P) (m : ℕ) :
    Subsingleton ((truncatedChevalleyFactorizationAlgebra k 𝔩 (m + 1)).obj (Opposite.op 0, S)) := by
  show Subsingleton (chevalleyTruncation k 𝔩 0 S (m + 1))
  have key : ∀ x ∈ chevalleyTruncation k 𝔩 0 S (m + 1), ∀ t, x t = 0 := by
    rintro _ ⟨c, rfl⟩ t
    have ht : t.1 = 0 := funext fun i => funext fun y => by
      by_contra hne
      have : Nonempty {j // t.1 j y ≠ 0} := ⟨⟨i, hne⟩⟩
      have h₁ := t.2.2 y
      have h₂ := Nat.card_pos (α := {j // t.1 j y ≠ 0})
      omega
    exact (congrArg (⇑c.1) ht).trans c.1.map_zero
  exact ⟨fun a b => Subtype.ext (funext fun t => (key a.1 a.2 t).trans (key b.1 b.2 t).symm)⟩

end General

/-- A point carries a nonzero degree-one class: `Ω(L)^1_{x} = 𝔩_x^*`. -/
theorem chevalleyFactorizationAlgebra_point_nontrivial :
    Nontrivial (((chevalleyFactorizationAlgebra DiscreteLine lineFamily).piece 1).obj
      Finset.univ) := by
  show Nontrivial (chevalleyCochains DiscreteLine lineFamily Finset.univ 1)
  refine ⟨⟨pointCochain _ ⟨PUnit.unit, Finset.mem_univ _⟩, 0, fun h => ?_⟩⟩
  have := congrArg (fun c : chevalleyCochains DiscreteLine lineFamily Finset.univ 1 =>
    c.1 fun _ _ => (1 : DiscreteLine)) h
  change (1 : DiscreteLine) = 0 at this
  exact one_ne_zero this

/-- `Ω(L)` for the discrete line `L = ℚ` over the one-point curve: `C^m_cont(∏_S ℚ)` with the
Chevalley differential and the cup product; degree one at the point is `ℚ^* ≠ 0`
(`chevalleyFactorizationAlgebra_point_nontrivial`). Degenerate (a point, abelian fibre, `d ≡ 0`):
the labelled model is `chevalleyGl2`. -/
noncomputable def chevalleyLine : GradedRanDiagram DiscreteLine PUnit.{1} :=
  chevalleyFactorizationAlgebra DiscreteLine lineFamily

/-- The degree-one part of `chevalleyLine` at the point is nonzero. -/
theorem chevalleyLine_point_nontrivial :
    Nontrivial ((chevalleyLine.piece 1).obj Finset.univ) :=
  chevalleyFactorizationAlgebra_point_nontrivial

/-- `𝔤𝔩₂(ℚ)` with the discrete topology (the product of discrete `ℚ`s): a non-abelian,
finite-dimensional, discrete Lie algebra. -/
instance : DiscreteTopology (Matrix (Fin 2) (Fin 2) DiscreteLine) :=
  inferInstanceAs (DiscreteTopology (Fin 2 → Fin 2 → DiscreteLine))

/-- The constant family `x ↦ 𝔤𝔩₂(ℚ)` (discrete) over the two-point curve `Bool`. -/
abbrev gl2Family : Bool → Type := fun _ => Matrix (Fin 2) (Fin 2) DiscreteLine

/-- `Ω(L)` for the non-abelian discrete fibre `𝔤𝔩₂(ℚ)` at each of the two points of `Bool`:
`d ≠ 0` (`chevalleyGl2_d_ne_zero`) and `ξ_x ∪ ξ_y ≠ 0` at `S = {x, y}`
(`chevalleyGl2_cup_ne_zero`). -/
noncomputable def chevalleyGl2 : GradedRanDiagram DiscreteLine Bool :=
  chevalleyFactorizationAlgebra DiscreteLine gl2Family

/-- The `(0, 0)` entry of a `2 × 2` matrix. -/
def entry00 : Matrix (Fin 2) (Fin 2) DiscreteLine →ₗ[DiscreteLine] DiscreteLine where
  toFun A := A 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The degree-one cochain `ξ_x : v ↦ (v₀)_x(0, 0)` on `∏_{y ∈ {x, y}} 𝔤𝔩₂`. -/
def gl2Cochain (x : Bool) : chevalleyCochains DiscreteLine gl2Family Finset.univ 1 :=
  ⟨AlternatingMap.ofSubsingleton (R := DiscreteLine)
    (M := ∀ y : ↥(Finset.univ : Finset Bool), gl2Family y) (N := DiscreteLine) (ι := Fin 1) 0
    (entry00 ∘ₗ LinearMap.proj (R := DiscreteLine)
      (φ := fun y : ↥(Finset.univ : Finset Bool) => gl2Family y) ⟨x, Finset.mem_univ x⟩),
    show IsLocallyConstant _ from IsLocallyConstant.of_discrete _⟩

/-- `ξ_x(w) = (w₀)_x(0, 0)`. -/
theorem gl2Cochain_apply (x : Bool)
    (w : Fin 1 → ∀ y : ↥(Finset.univ : Finset Bool), gl2Family y) :
    (gl2Cochain x).1 w = w 0 ⟨x, Finset.mem_univ x⟩ 0 0 :=
  rfl

/-- The two permutations of a two-element set, as `Fin 0 ⊕ Fin 2`. -/
theorem perm_fin0_fin2 :
    ∀ π : Equiv.Perm (Fin 0 ⊕ Fin 2), π = 1 ∨ π = Equiv.swap (.inr 0) (.inr 1) := by
  decide

/-- The two permutations of a two-element set, as `Fin 1 ⊕ Fin 1`. -/
theorem perm_fin1_fin1 :
    ∀ π : Equiv.Perm (Fin 1 ⊕ Fin 1), π = 1 ∨ π = Equiv.swap (.inl 0) (.inr 0) := by
  decide

/-- The shuffle formula for the Chevalley differential with trivial coefficients. -/
theorem alternatingDifferential_succ_apply {k L : Type*} [CommRing k] [LieRing L]
    [LieAlgebra k L] (m : ℕ) (c : L [⋀^Fin (m + 1)]→ₗ[k] TrivialLieModule k L k)
    (v : Fin (m + 2) → L) :
    LieModule.Cohomology.alternatingDifferential k L (TrivialLieModule k L k) (m + 1) c v =
      -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
        c (Matrix.vecCons ⁅v (finSumFinEquiv (σ.out (.inr 0))), v (finSumFinEquiv (σ.out (.inr 1)))⁆
          fun i => v (finSumFinEquiv (σ.out (.inl i)))) := by
  have h0 : (LinearMap.mk₂ k (fun (c : L [⋀^Fin (m + 1)]→ₗ[k] TrivialLieModule k L k) x =>
      (LieModule.toEnd k L (TrivialLieModule k L k) x).compAlternatingMap c)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp)) = 0 := by
    ext c x w
    simp only [LinearMap.mk₂_apply, LinearMap.compAlternatingMap_apply,
      LieModule.toEnd_apply_apply, trivial_lie_zero, LinearMap.zero_apply,
      AlternatingMap.zero_apply]
  simp only [LieModule.Cohomology.alternatingDifferential, h0, LinearMap.comp_zero,
    LinearMap.coe_mk, AddHom.coe_mk, zero_add, AlternatingMap.neg_apply,
    AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domCoprod_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  conv_lhs => rw [← Quotient.out_eq' σ]
  rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, Function.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [Units.smul_def, TensorProduct.smul_tmul', TensorProduct.comm_tmul,
    TensorProduct.uncurry_apply, LinearMap.map_smul_of_tower, LinearMap.comp_apply,
    LinearEquiv.coe_coe, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.curryLeft_apply_apply]
  rfl

/-- `alternatingDifferential_succ_apply` for `k`-valued cochains. -/
theorem alternatingDifferential_succ_apply' {k L : Type*} [CommRing k] [LieRing L]
    [LieAlgebra k L] (m : ℕ) (c : L [⋀^Fin (m + 1)]→ₗ[k] k) (v : Fin (m + 2) → L) :
    LieModule.Cohomology.alternatingDifferential k L (TrivialLieModule k L k) (m + 1) c v =
      -∑ σ : Equiv.Perm.ModSumCongr (Fin m) (Fin 2), Equiv.Perm.sign σ.out •
        c (Matrix.vecCons ⁅v (finSumFinEquiv (σ.out (.inr 0))), v (finSumFinEquiv (σ.out (.inr 1)))⁆
          fun i => v (finSumFinEquiv (σ.out (.inl i)))) :=
  alternatingDifferential_succ_apply m c v

/-- The shuffle formula for the cup product of `k`-valued cochains. -/
theorem cup_apply_eq_sum {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L] {p q : ℕ}
    (a : L [⋀^Fin p]→ₗ[k] k) (b : L [⋀^Fin q]→ₗ[k] k) (v : Fin (p + q) → L) :
    LieModule.Cohomology.cup k L a b v =
      ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q), Equiv.Perm.sign σ.out •
        (a (fun i => v (finSumFinEquiv (σ.out (.inl i)))) *
          b (fun i => v (finSumFinEquiv (σ.out (.inr i))))) := by
  simp only [LieModule.Cohomology.cup, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, FunLike.coe_sum,
    Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs => rw [← Quotient.out_eq' σ]
  rw [AlternatingMap.domCoprod.summand_mk'', FunLike.coe_smul, Pi.smul_apply]
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap, Function.comp_apply]
  rw [Units.smul_def, LinearMap.map_smul_of_tower, LinearMap.mul'_apply, Units.smul_def]

/-- `(E₁₂, E₂₁)` at every point. -/
def gl2Pair : Fin 2 → ∀ y : ↥(Finset.univ : Finset Bool), gl2Family y :=
  ![fun _ => Matrix.single 0 1 1, fun _ => Matrix.single 1 0 1]

/-- `d ≠ 0` on `Ω(𝔤𝔩₂)`: `dξ(E₁₂, E₂₁) = -ξ⁅E₁₂, E₂₁⁆ ≠ 0` for `ξ = ξ_x`. -/
theorem chevalleyGl2_d_ne_zero : (chevalleyGl2.d 1).app Finset.univ ≠ 0 := by
  intro h
  have h1 : chevalleyDifferential DiscreteLine gl2Family Finset.univ 1 (gl2Cochain true) = 0 :=
    congrArg (fun φ => φ.hom (gl2Cochain true)) h
  have h2 := congrArg (fun c : chevalleyCochains DiscreteLine gl2Family Finset.univ 2 =>
    c.1 gl2Pair) h1
  change LieModule.Cohomology.alternatingDifferential DiscreteLine
    (∀ y : ↥(Finset.univ : Finset Bool), gl2Family y)
    (TrivialLieModule DiscreteLine (∀ y : ↥(Finset.univ : Finset Bool), gl2Family y) DiscreteLine)
    1 (gl2Cochain true).1 gl2Pair = 0 at h2
  rw [alternatingDifferential_succ_apply' 0] at h2
  have hev : ∀ (i j : Fin 2) (f : Fin 0 → ∀ y : ↥(Finset.univ : Finset Bool), gl2Family y),
      (gl2Cochain true).1 (Matrix.vecCons ⁅gl2Pair i, gl2Pair j⁆ f) =
        (gl2Pair i ⟨true, Finset.mem_univ _⟩ * gl2Pair j ⟨true, Finset.mem_univ _⟩ -
          gl2Pair j ⟨true, Finset.mem_univ _⟩ * gl2Pair i ⟨true, Finset.mem_univ _⟩) 0 0 :=
    fun _ _ _ => rfl
  have he0 : finSumFinEquiv (Sum.inr 0 : Fin 0 ⊕ Fin 2) = 0 := rfl
  have he1 : finSumFinEquiv (Sum.inr 1 : Fin 0 ⊕ Fin 2) = 1 := rfl
  have key : ∀ π : Equiv.Perm (Fin 0 ⊕ Fin 2), (Equiv.Perm.sign π •
      (gl2Cochain true).1 (Matrix.vecCons ⁅gl2Pair (finSumFinEquiv (π (.inr 0))),
        gl2Pair (finSumFinEquiv (π (.inr 1)))⁆ fun i => gl2Pair (finSumFinEquiv (π (.inl i)))) :
        DiscreteLine) = 1 := by
    intro π
    rcases perm_fin0_fin2 π with rfl | rfl
    · rw [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, Equiv.Perm.one_apply, he0, he1,
        hev]
      simp only [Fintype.univ_bool, gl2Pair, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.single_mul_single_same, mul_one, Matrix.sub_apply, Matrix.single_apply_same,
        one_ne_zero, and_self, not_false_eq_true, Matrix.single_apply_of_ne, sub_zero]
    · rw [Equiv.Perm.sign_swap (by decide), Equiv.swap_apply_left, Equiv.swap_apply_right, he0,
        he1, hev]
      simp only [Fintype.univ_bool, gl2Pair, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.single_mul_single_same, mul_one, Matrix.sub_apply, one_ne_zero, and_self,
        not_false_eq_true, Matrix.single_apply_of_ne, Matrix.single_apply_same, zero_sub,
        smul_neg, Units.neg_smul, one_smul, neg_neg]
  simp only [key, Finset.sum_const, Finset.card_univ] at h2
  have h3 : -(Fintype.card (Equiv.Perm.ModSumCongr (Fin 0) (Fin 2)) • (1 : DiscreteLine)) = 0 :=
    h2
  have : CharZero DiscreteLine := inferInstanceAs (CharZero ℚ)
  rw [neg_eq_zero, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h3
  exact Fintype.card_ne_zero h3

/-- `(v₀, v₁)` with `ξ_x(v₀) ξ_y(v₁) = 1 = -ξ_x(v₁) ξ_y(v₀)`. -/
def gl2CupPair : Fin 2 → ∀ y : ↥(Finset.univ : Finset Bool), gl2Family y :=
  ![fun y => if y.1 then Matrix.single 0 0 1 else -Matrix.single 0 0 1,
    fun _ => Matrix.single 0 0 1]

/-- `ξ_x ∪ ξ_y ≠ 0` at `S = {x, y}`, `x ≠ y`: the product of `Ω(𝔤𝔩₂)` is nonzero. -/
theorem chevalleyGl2_cup_ne_zero :
    ((chevalleyGl2.mul 1 1).app Finset.univ).hom (gl2Cochain true ⊗ₜ gl2Cochain false) ≠ 0 := by
  intro h
  have h1 : chevalleyCup DiscreteLine gl2Family Finset.univ 1 1 (gl2Cochain true)
      (gl2Cochain false) = 0 := h
  have h2 := congrArg (fun c : chevalleyCochains DiscreteLine gl2Family Finset.univ (1 + 1) =>
    c.1 gl2CupPair) h1
  change LieModule.Cohomology.cup DiscreteLine _ (gl2Cochain true).1 (gl2Cochain false).1
    gl2CupPair = 0 at h2
  rw [cup_apply_eq_sum] at h2
  have he0 : finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) = 0 := rfl
  have he1 : finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) = 1 := rfl
  have key : ∀ π : Equiv.Perm (Fin 1 ⊕ Fin 1), (Equiv.Perm.sign π •
      ((gl2Cochain true).1 (fun i => gl2CupPair (finSumFinEquiv (π (.inl i)))) *
        (gl2Cochain false).1 (fun i => gl2CupPair (finSumFinEquiv (π (.inr i))))) :
        DiscreteLine) = 1 := by
    intro π
    rcases perm_fin1_fin1 π with rfl | rfl
    · rw [Equiv.Perm.sign_one, one_smul, gl2Cochain_apply, gl2Cochain_apply]
      simp only [gl2CupPair, Fintype.univ_bool, Fin.isValue, Nat.reduceAdd, Equiv.Perm.coe_one,
        id_eq, he0, Matrix.cons_val', ↓reduceIte, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.single_apply_same, he1, Bool.false_eq_true, Matrix.cons_val_one, mul_one]
    · rw [Equiv.Perm.sign_swap (by decide), gl2Cochain_apply, gl2Cochain_apply]
      simp only [gl2CupPair, Fintype.univ_bool, Fin.isValue, Nat.reduceAdd,
        Equiv.swap_apply_left, he1, Matrix.cons_val', ↓reduceIte, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Matrix.single_apply_same, Equiv.swap_apply_right, he0,
        Bool.false_eq_true, Matrix.cons_val_zero, Matrix.neg_apply, mul_neg, mul_one, smul_neg,
        Units.neg_smul, one_smul, neg_neg]
  simp only [key, Finset.sum_const, Finset.card_univ] at h2
  have : CharZero DiscreteLine := inferInstanceAs (CharZero ℚ)
  rw [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h2
  exact Fintype.card_ne_zero h2

/-- Continuity: on the connected line `ℝ` no nonzero cochain is continuous into discrete `ℝ`. -/
theorem chevalleyFactorizationAlgebra_real_subsingleton (S : Finset PUnit.{1}) (m : ℕ) :
    Subsingleton (((chevalleyFactorizationAlgebra ℝ (fun _ : PUnit.{1} => ℝ)).piece (m + 1)).obj
      S) := by
  show Subsingleton (chevalleyCochains ℝ (fun _ : PUnit.{1} => ℝ) S (m + 1))
  refine ⟨fun a b => Subtype.ext (AlternatingMap.ext fun v => ?_)⟩
  rw [(show IsLocallyConstant ⇑a.1 from a.2).apply_eq_of_preconnectedSpace v 0,
    (show IsLocallyConstant ⇑b.1 from b.2).apply_eq_of_preconnectedSpace v 0, a.1.map_zero,
    b.1.map_zero]

/-- The ones tuple is `1`-bounded at a single point. -/
def onesTuple : chevalleyBoundedTuples lineFamily 1 Finset.univ 1 :=
  ⟨fun _ _ => 1, fun _ y z _ _ => Subtype.ext (Subsingleton.elim _ _),
    fun _ => (Finite.card_subtype_le _).trans
      (by simp only [Nat.card_eq_fintype_card, Fintype.card_fin, le_refl])⟩

/-- `Ω(L)_1` keeps degree one at a point: `C^1(𝔩_x) ⊂ C(𝔩_x)_1`. -/
theorem truncatedChevalleyFactorizationAlgebra_one_point_nontrivial :
    Nontrivial ((truncatedChevalleyFactorizationAlgebra DiscreteLine lineFamily 1).obj
      (Opposite.op 1, Finset.univ)) := by
  show Nontrivial (chevalleyTruncation DiscreteLine lineFamily 1 Finset.univ 1)
  refine ⟨⟨⟨_, pointCochain _ ⟨PUnit.unit, Finset.mem_univ _⟩, rfl⟩, 0, fun h => ?_⟩⟩
  have := congrArg (fun x : chevalleyTruncation DiscreteLine lineFamily 1 Finset.univ 1 =>
    x.1 onesTuple) h
  change (1 : DiscreteLine) = 0 at this
  exact one_ne_zero this

/-- The arc fibres `L⁺(n')_x = ℚ[[t]] ⊗ n'_x`, `n'_x = ℚ` discrete. -/
abbrev arcFamily : PUnit.{1} → Type := fun x => ArcAlgebra DiscreteLine (lineFamily x)

/-- The degree-one cochain `v ↦ j`-th coefficient of `v₀` at the point, on `L⁺(n')`. -/
noncomputable def arcCoeffCochain (j : ℕ) :
    ((arcChevalleyFactorizationAlgebra DiscreteLine lineFamily).piece 1).obj Finset.univ :=
  ⟨AlternatingMap.ofSubsingleton (R := DiscreteLine)
    (M := ∀ y : ↥(Finset.univ : Finset PUnit.{1}), arcFamily y) (N := DiscreteLine) (ι := Fin 1) 0
    ((LinearMap.proj (R := DiscreteLine) (φ := fun _ : ℕ => DiscreteLine) j ∘ₗ
      ArcAlgebra.coeffs DiscreteLine DiscreteLine) ∘ₗ LinearMap.proj (R := DiscreteLine)
        (φ := fun y : ↥(Finset.univ : Finset PUnit.{1}) => arcFamily y)
          ⟨PUnit.unit, Finset.mem_univ _⟩),
    (IsLocallyConstant.iff_continuous _).2 (show Continuous fun v : Fin 1 →
      ∀ y : ↥(Finset.univ : Finset PUnit.{1}), arcFamily y => ArcAlgebra.coeffs DiscreteLine
        DiscreteLine (v 0 ⟨PUnit.unit, Finset.mem_univ _⟩) j from (continuous_apply j).comp
          (continuous_induced_dom.comp ((continuous_apply _).comp (continuous_apply 0))))⟩

/-- `arcCoeffCochain j` at `f ⊗ 1` is the `j`-th coefficient of `f`. -/
theorem arcCoeffCochain_apply (j : ℕ) (f : PowerSeries DiscreteLine) :
    (arcCoeffCochain j).1 (fun _ _ => (f ⊗ₜ (1 : DiscreteLine) : ArcAlgebra DiscreteLine
      DiscreteLine)) = PowerSeries.coeff j f := by
  simp only [arcCoeffCochain, AlternatingMap.ofSubsingleton_apply_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, ArcAlgebra.coeffs, LinearMap.pi_apply, TensorProduct.lift.tmul,
    LinearMap.lsmul_apply, smul_eq_mul, mul_one]

/-- `Ω(n')` has a nonzero degree-one class at a point (the continuous dual `n'^* t⁻¹`). -/
theorem arcChevalleyFactorizationAlgebra_point_nontrivial :
    Nontrivial (((arcChevalleyFactorizationAlgebra DiscreteLine lineFamily).piece 1).obj
      Finset.univ) := by
  refine ⟨⟨arcCoeffCochain 0, 0, fun h => ?_⟩⟩
  have := congrArg (fun c : ((arcChevalleyFactorizationAlgebra DiscreteLine lineFamily).piece
    1).obj Finset.univ => c.1 fun _ _ => ((1 : PowerSeries DiscreteLine) ⊗ₜ (1 : DiscreteLine) :
      ArcAlgebra DiscreteLine DiscreteLine)) h
  simp only [arcCoeffCochain_apply, PowerSeries.coeff_zero_eq_constantCoeff, map_one] at this
  exact one_ne_zero this

/-- In degree one at a point `Ω(n')` is at least two-dimensional (`n'^* t⁻¹ ⊕ n'^* t⁻²`): the arc
fibre is bigger than `n'`. -/
theorem arcChevalleyFactorizationAlgebra_point_two_independent :
    ∃ a b : ((arcChevalleyFactorizationAlgebra DiscreteLine lineFamily).piece 1).obj
      Finset.univ, LinearIndependent DiscreteLine ![a, b] := by
  refine ⟨arcCoeffCochain 0, arcCoeffCochain 1, LinearIndependent.pair_iff.2 fun s t h => ?_⟩
  have ev := fun f : PowerSeries DiscreteLine => congrArg
    (fun c : ((arcChevalleyFactorizationAlgebra DiscreteLine lineFamily).piece 1).obj
      Finset.univ => c.1 fun _ _ => (f ⊗ₜ (1 : DiscreteLine) : ArcAlgebra DiscreteLine
        DiscreteLine)) h
  have h1 : s * PowerSeries.coeff 0 (1 : PowerSeries DiscreteLine) +
      t * PowerSeries.coeff 1 (1 : PowerSeries DiscreteLine) = 0 := by
    rw [← arcCoeffCochain_apply, ← arcCoeffCochain_apply]; exact ev 1
  have h2 : s * PowerSeries.coeff 0 (PowerSeries.X : PowerSeries DiscreteLine) +
      t * PowerSeries.coeff 1 (PowerSeries.X : PowerSeries DiscreteLine) = 0 := by
    rw [← arcCoeffCochain_apply, ← arcCoeffCochain_apply]; exact ev PowerSeries.X
  simp only [PowerSeries.coeff_one, PowerSeries.coeff_zero_X, PowerSeries.coeff_one_X,
    one_ne_zero, if_true, if_false, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- `⊠ = ⊗`, `j_*j^* = id` with unit `id`, `Δ_! = id` on `ℚ`-modules. -/
noncomputable def tensorAmbient (unit : 𝟭 (ModuleCat.{0} ℚ) ⟶ 𝟭 _) :
    ChiralAlgebra.BracketAmbient (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) where
  boxtimes := curriedTensor _
  jj := 𝟭 _
  unit := unit
  diag := 𝟭 _

/-- The bracket `λ : ℚ ⊗ ℚ ≅ ℚ` is nonzero on `A ⊠ A`: not commutative. -/
theorem not_isCommutative_unitor :
    ¬ ChiralAlgebra.IsCommutative (tensorAmbient (𝟙 _)) (A := 𝟙_ (ModuleCat.{0} ℚ))
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  intro h
  have h0 : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = 0 := by
    have h' : 𝟙 _ ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = 0 := h
    rwa [Category.id_comp] at h'
  have h1 := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv_hom_id
  rw [h0, comp_zero] at h1
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ => f.hom (1 : ℚ)) h1
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_id, LinearMap.id_apply] at h2
  exact (show (0 : ℚ) ≠ 1 from zero_ne_one) h2

/-- If `A ⊠ A → j_*j^*(A ⊠ A)` is zero, every bracket (even an isomorphism) is commutative. -/
theorem isCommutative_of_unit_zero :
    ChiralAlgebra.IsCommutative (tensorAmbient 0) (A := 𝟙_ (ModuleCat.{0} ℚ))
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  simp only [ChiralAlgebra.IsCommutative, tensorAmbient, NatTrans.app_zero, zero_comp]
  rfl

open RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley in
/-- `D(𝔸²)` has zero morphisms (the zero linear map commutes with `x₁, x₂, ∂₁, ∂₂`). -/
instance {k : Type} [CommRing k] : HasZeroMorphisms (DMod2 k) where
  zero _ N := ⟨{ f := 0
                 hX₁ := fun _ => (map_zero N.X₁).symm
                 hX₂ := fun _ => (map_zero N.X₂).symm
                 hD₁ := fun _ => (map_zero N.D₁).symm
                 hD₂ := fun _ => (map_zero N.D₂).symm }⟩
  comp_zero f _ := DMod2.hom_ext (LinearMap.zero_comp f.f)
  zero_comp _ _ _ f := DMod2.hom_ext (LinearMap.comp_zero f.f)

open RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley in
/-- The source's basic example in the source's ambient (`D`-modules on `𝔸¹`, `𝔸²`): every
bracket `μ : j_*j^*(𝒪 ⊠ 𝒪) → Δ_!𝒪` on `𝒪 = ℚ[x]` is commutative. `s = μ(1 ⊗ 1)` has
`∂₂ s = 0` and `∂₂ = -∂ₜ` is injective on `Δ_!𝒪`, so `s = 0`; `x₁`, `x₂`-linearity kills
`xᵃ ⊗ xᵇ`. -/
theorem isCommutative_polyDMod
    (μ : dModuleBracketAmbient.jj.obj ((dModuleBracketAmbient.boxtimes.obj polyDMod).obj
      polyDMod) ⟶ dModuleBracketAmbient.diag.obj polyDMod) :
    ChiralAlgebra.IsCommutative dModuleBracketAmbient μ := by
  let ν : box polyDMod polyDMod ⟶ polyDMod.diag := dModuleBracketAmbient.unit.app _ ≫ μ
  let F : Polynomial ℚ ⊗[ℚ] Polynomial ℚ →ₗ[ℚ] ℕ →₀ Polynomial ℚ := ν.f
  have h11 : F ((1 : Polynomial ℚ) ⊗ₜ (1 : Polynomial ℚ)) = 0 := by
    have h : F (TensorProduct.map LinearMap.id Polynomial.derivative
        ((1 : Polynomial ℚ) ⊗ₜ[ℚ] (1 : Polynomial ℚ))) =
        -Finsupp.lmapDomain (Polynomial ℚ) ℚ Nat.succ (F (1 ⊗ₜ 1)) :=
      ν.hD₂ ((1 : Polynomial ℚ) ⊗ₜ (1 : Polynomial ℚ))
    rw [TensorProduct.map_tmul, Polynomial.derivative_one, TensorProduct.tmul_zero, map_zero,
      eq_comm, neg_eq_zero, Finsupp.lmapDomain_apply] at h
    exact Finsupp.mapDomain_injective Nat.succ_injective (h.trans Finsupp.mapDomain_zero.symm)
  have hX₁ : ∀ p q : Polynomial ℚ, F (p ⊗ₜ q) = 0 → F ((Polynomial.X * p) ⊗ₜ q) = 0 := by
    intro p q hpq
    have h : F (TensorProduct.map (LinearMap.mulLeft ℚ Polynomial.X) LinearMap.id (p ⊗ₜ q)) =
        polyDMod.dU (F (p ⊗ₜ q)) := ν.hX₁ (p ⊗ₜ q)
    rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply] at h
    exact h.trans ((congrArg _ hpq).trans (map_zero _))
  have hX₂ : ∀ p q : Polynomial ℚ, F (p ⊗ₜ q) = 0 → F (p ⊗ₜ (Polynomial.X * q)) = 0 := by
    intro p q hpq
    have h : F (TensorProduct.map LinearMap.id (LinearMap.mulLeft ℚ Polynomial.X) (p ⊗ₜ q)) =
        (polyDMod.dU - polyDMod.dT) (F (p ⊗ₜ q)) := ν.hX₂ (p ⊗ₜ q)
    rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply] at h
    exact h.trans ((congrArg _ hpq).trans (map_zero _))
  have hC : ∀ a : ℚ, Polynomial.C a = a • (1 : Polynomial ℚ) := fun a => by
    rw [Polynomial.smul_eq_C_mul, mul_one]
  have hXn : ∀ (a : ℚ) (n : ℕ), Polynomial.C a * Polynomial.X ^ (n + 1) =
      Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := fun a n => by ring
  have h1q : ∀ q : Polynomial ℚ, F ((1 : Polynomial ℚ) ⊗ₜ q) = 0 := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [hC, TensorProduct.tmul_smul, map_smul, h11, smul_zero]
    | add q q' hq hq' => rw [TensorProduct.tmul_add, map_add, hq, hq', add_zero]
    | monomial n a h => rw [hXn]; exact hX₂ _ _ h
  have hpq : ∀ p q : Polynomial ℚ, F (p ⊗ₜ q) = 0 := by
    intro p q
    induction p using Polynomial.induction_on with
    | C a => rw [hC, ← TensorProduct.smul_tmul', map_smul, h1q, smul_zero]
    | add p p' hp hp' => rw [TensorProduct.add_tmul, map_add, hp, hp', add_zero]
    | monomial n a h => rw [hXn]; exact hX₁ _ _ h
  have hF : F = 0 := TensorProduct.ext' fun p q => (hpq p q).trans (LinearMap.zero_apply _).symm
  exact DMod2.hom_ext hF

/-- The trivial modification `(ℚ, id)` of `L = ℚ` (`j = id`). -/
def trivialModif : (⊤ : ObjectProperty (LieStarAlgebra.Modif (𝟭 (ModuleCat.{0} ℚ))
    (ModuleCat.of ℚ ℚ))).FullSubcategory :=
  ⟨⟨CostructuredArrow.mk (𝟙 ((𝟭 (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ))),
    (inferInstance : IsIso (𝟙 _))⟩, trivial⟩

/-- `α' = id` restricts to `α = id`: `(ℚ, id) ∈ C_{L̃}`. -/
theorem isModifCompatible_id : LieStarAlgebra.isModifCompatible (𝟭 (ModuleCat.{0} ℚ)) ⊤
    (𝟙 (ModuleCat.of ℚ ℚ)) (CostructuredArrow.mk (Y := trivialModif) (𝟙 (ModuleCat.of ℚ ℚ))) :=
  (Category.comp_id _).symm

/-- `α' = -id` does not restrict to `α = id`: excluded from `C_{L̃}`. -/
theorem not_isModifCompatible_neg : ¬ LieStarAlgebra.isModifCompatible (𝟭 (ModuleCat.{0} ℚ)) ⊤
    (𝟙 (ModuleCat.of ℚ ℚ)) (CostructuredArrow.mk (Y := trivialModif) (-𝟙 (ModuleCat.of ℚ ℚ))) := by
  intro h
  have := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ))
    (show -𝟙 (ModuleCat.of ℚ ℚ) = 𝟙 _ ≫ 𝟙 _ from h)
  norm_num at this

end ChevalleySanity
