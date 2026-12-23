import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

universe u

noncomputable section

open CategoryTheory Limits Simplicial Opposite

/-- Linear chains on `k` vertices in a convex `Y`: `LCₙ(Y)` free on `[w₀, …, wₙ]` for `k = n + 1`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, 1.21–1.23; Boardman, The Cone
Operator in Singular Homology.
Catalogue: ht-def-linear-chain-complex. -/
abbrev LinearChain {E : Type u} (Y : Set E) (k : ℕ) : Type u := (Fin k → Y) →₀ ℤ

namespace LinearChain
variable {E : Type u} [AddCommGroup E] [Module ℝ E] (Y : Set E)

/-- The boundary `∂[w₀, …, wₙ] = Σᵢ (-1)ⁱ [w₀, …, ŵᵢ, …, wₙ]`; `∂[w₀] = [∅]` is the augmentation.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, 1.21–1.23; Boardman, The Cone
Operator in Singular Homology.
Catalogue: ht-def-linear-chain-complex. -/
def boundary (k : ℕ) : LinearChain Y (k + 1) →ₗ[ℤ] LinearChain Y k :=
  Finsupp.linearCombination ℤ fun w =>
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (Fin.removeNth i w) 1

/-- The augmented linear chain complex `LC(Y)`, degree `k` being `LC_{k-1}(Y)` (`LC₋₁ = ℤ[∅]`).
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, 1.21–1.23; Boardman, The Cone
Operator in Singular Homology.
Catalogue: ht-def-linear-chain-complex. -/
def chainComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (LinearChain Y k))
    (fun k => ModuleCat.ofHom (boundary Y k)) fun k => by
    have key (w : Fin (k + 1 + 1) → Y) :
        boundary Y k (boundary Y (k + 1) (Finsupp.single w 1)) = 0 := by
      simp only [boundary, Finsupp.linearCombination_single, map_sum, map_zsmul,
        Finset.smul_sum, smul_smul]
      rw [← Finset.sum_product']
      refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
        (fun ⟨i, j⟩ _ => ?_) (fun p _ _ h => Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h))
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨i, j⟩ _ => Prod.ext (Fin.succAbove_succAbove_predAbove i j)
          (Fin.predAbove_predAbove_succAbove i j))
      dsimp only
      rw [Fin.removeNth_removeNth_eq_swap w j i, ← add_smul]
      convert zero_smul ℤ _ using 2
      rcases lt_or_ge j.castSucc i with h | h
      · have e1 : ((i.succAbove j : Fin (k + 2)) : ℕ) = j := by
          rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl
        have e2 : ((j.predAbove i : Fin (k + 1)) : ℕ) + 1 = i := by
          have : (j : ℕ) < i := h
          rw [Fin.predAbove_of_castSucc_lt _ _ h]; simp only [Fin.val_pred]; omega
        rw [e1, ← e2]; ring
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
        simp only [Fin.val_succ, Fin.coe_castPred]; ring
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun w z => ?_)
    rw [← Finsupp.smul_single_one]; simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply, map_smul, key, smul_zero]

/-- The cone operator `b : LCₙ(Y) → LCₙ₊₁(Y)`, `b[w₀, …, wₙ] = [b, w₀, …, wₙ]` and `b[∅] = [b]`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, 1.21–1.23; Boardman, The Cone
Operator in Singular Homology.
Catalogue: ht-con-cone-operator. -/
def cone {Y : Set E} (b : Y) (k : ℕ) : LinearChain Y k →ₗ[ℤ] LinearChain Y (k + 1) :=
  Finsupp.lmapDomain ℤ ℤ (Matrix.vecCons b)

variable {Y}
/-- The barycenter `b_λ = Σᵢ wᵢ / (n + 1)` of `λ = [w₀, …, wₙ]`, the image of that of `Δⁿ`.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, 1.25, (1.26); Friedl, Algebraic
topology I-VI.
Catalogue: ht-con-barycentric-subdivision-chain-operator. -/
def barycenter (hY : Convex ℝ Y) {k : ℕ} (w : Fin (k + 1) → Y) : Y :=
  ⟨Finset.univ.centerMass (fun _ => (1 : ℝ)) (fun i => (w i : E)),
    hY.centerMass_mem (fun _ _ => zero_le_one)
      (Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty) (fun i _ => (w i).2)⟩

/-- The subdivision operator `S : LCₙ(Y) → LCₙ(Y)`: `S[∅] = [∅]` and `S λ = b_λ(S ∂λ)`.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, 1.25, (1.26); Friedl, Algebraic
topology I-VI.
Catalogue: ht-con-barycentric-subdivision-chain-operator. -/
def subdivision (hY : Convex ℝ Y) (k : ℕ) : LinearChain Y k →ₗ[ℤ] LinearChain Y k :=
  match k with
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℤ fun w =>
      cone (barycenter hY w) k (subdivision hY k (boundary Y k (Finsupp.single w 1)))

/-- The operator `T : LCₙ(Y) → LCₙ₊₁(Y)`: `T = 0` on `LC₋₁(Y)`, `T λ = b_λ(λ − T ∂λ)`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, (1.28) and 1.33.
Catalogue: ht-con-chain-homotopy-realizing-barycentric-subdivision. -/
def subdivisionHomotopy (hY : Convex ℝ Y) (k : ℕ) :
    LinearChain Y k →ₗ[ℤ] LinearChain Y (k + 1) :=
  match k with
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℤ fun w =>
      cone (barycenter hY w) (k + 1)
        (Finsupp.single w 1 - subdivisionHomotopy hY k (boundary Y k (Finsupp.single w 1)))

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The linear map `λ = [w₀, …, wₙ] : Δⁿ → Y`, `t ↦ Σᵢ tᵢ wᵢ`, as a singular simplex of `Y`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, 1.21–1.23; Boardman, The Cone
Operator in Singular Homology.
Catalogue: ht-def-linear-chain-complex. -/
def linearSimplex (hY : Convex ℝ Y) {n : ℕ} (w : Fin (n + 1) → Y) :
    C(stdSimplex ℝ (Fin (n + 1)), Y) where
  toFun t := ⟨∑ i, t.1 i • (w i : E), hY.sum_mem (fun i _ => t.2.1 i) t.2.2 (fun i _ => (w i).2)⟩
  continuous_toFun := (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const).subtype_mk _
end LinearChain

namespace TopCat
variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- The pushforward `σ♯ c = Σ cᵥ (σ ∘ λᵥ) : R ⟶ C_m(X)` of a linear chain `c` of `Δⁿ` along `σ`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, (1.28) and 1.33.
Catalogue: ht-con-barycentric-subdivision-chain-operator-singular-chains. -/
def pushLinearChain {X : TopCat.{u}} {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) {m : ℕ}
    (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) (m + 1)) :
    R ⟶ ((toSSet.obj X).chainComplex R).X m :=
  Finsupp.sum c fun w z => z • (toSSet.obj X).ιChainComplex ((X.toSSetObjEquiv (op ⦋m⦌)).symm
    (σ.comp (LinearChain.linearSimplex (convex_stdSimplex ℝ (Fin (n + 1))) w)))

/-- The subdivision operator `S : Cₙ(X) → Cₙ(X)`, `Sσ = σ♯(SΔⁿ)`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6, (1.28) and 1.33.
Catalogue: ht-con-barycentric-subdivision-chain-operator-singular-chains. -/
def barycentricSubdivision (X : TopCat.{u}) (n : ℕ) :
    ((toSSet.obj X).chainComplex R).X n ⟶ ((toSSet.obj X).chainComplex R).X n :=
  Cofan.IsColimit.desc ((toSSet.obj X).isColimitChainComplexXCofan R n) fun σ =>
    pushLinearChain R (n := n) (X.toSSetObjEquiv (op ⦋n⦌) σ)
      (LinearChain.subdivision (convex_stdSimplex ℝ (Fin (n + 1))) (n + 1)
        (Finsupp.single (fun i => stdSimplex.vertex i) 1))

/-- The operator `T : Cₙ(X) → Cₙ₊₁(X)`, `Tσ = σ♯(TΔⁿ)`, with `∂T + T∂ = 1 − S`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6: 1.30, 1.33, Lemma 1.34; small
chains before Theorem 1.18; Friedman, Singular intersection homology.
Catalogue: ht-con-chain-homotopy-realizing-barycentric-subdivision-singular-ch. -/
def barycentricSubdivisionHomotopy (X : TopCat.{u}) (n : ℕ) :
    ((toSSet.obj X).chainComplex R).X n ⟶ ((toSSet.obj X).chainComplex R).X (n + 1) :=
  Cofan.IsColimit.desc ((toSSet.obj X).isColimitChainComplexXCofan R n) fun σ =>
    pushLinearChain R (n := n) (X.toSSetObjEquiv (op ⦋n⦌) σ)
      (LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ (Fin (n + 1))) (n + 1)
        (Finsupp.single (fun i => stdSimplex.vertex i) 1))

/-- The iterate `Sᵐ : Cₙ(X) → Cₙ(X)` of the subdivision operator (`S⁰ = 1`).
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6: 1.30, 1.33, Lemma 1.34; small
chains before Theorem 1.18; Friedman, Singular intersection homology.
Catalogue: ht-con-telescoping-chain-homotopy-for-iterated-barycentric-subdivis. -/
def iteratedSubdivision (X : TopCat.{u}) (m n : ℕ) :
    ((toSSet.obj X).chainComplex R).X n ⟶ ((toSSet.obj X).chainComplex R).X n :=
  match m with
  | 0 => 𝟙 _
  | m + 1 => iteratedSubdivision X m n ≫ barycentricSubdivision R X n

/-- The telescoping operator `Dₘ = Σ_{0 ≤ i < m} T Sⁱ : Cₙ(X) → Cₙ₊₁(X)` (`Sⁱ` first).
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Lemma 1.34.
Catalogue: ht-con-telescoping-chain-homotopy-for-iterated-barycentric-subdivis. -/
def iteratedSubdivisionHomotopy (X : TopCat.{u}) (m n : ℕ) :
    ((toSSet.obj X).chainComplex R).X n ⟶ ((toSSet.obj X).chainComplex R).X (n + 1) :=
  ∑ i ∈ Finset.range m, iteratedSubdivision R X i n ≫ barycentricSubdivisionHomotopy R X n

/-- `c : R ⟶ Cₙ(X)` lies in `Cₙᵁ(X)`: it factors through the chains on simplices in some `U j`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §6: 1.30, 1.33, Lemma 1.34; small
chains before Theorem 1.18; Friedman, Singular intersection homology.
Catalogue: ht-con-operator-d-built-from-m-fold-subdivision-homotopies. -/
def IsSmallChain {X : TopCat.{u}} {ι : Type*} (U : ι → Set X) {n : ℕ}
    (c : R ⟶ ((toSSet.obj X).chainComplex R).X n) : Prop :=
  ∃ g : R ⟶ ∐ fun _ : {σ : (toSSet.obj X) _⦋n⦌ //
      ∃ j, Set.range (X.toSSetObjEquiv (op ⦋n⦌) σ) ⊆ U j} => R,
    g ≫ Sigma.desc (fun σ => (toSSet.obj X).ιChainComplex σ.1) = c

open Classical in
/-- `m(σ)`: the least `m` such that every simplex of `Sᵐ(Δⁿ)` is carried by `σ` into some `U j`
(tested on the tuples of `Sᵐ[e₀, …, eₙ]`, not on the chain `Sᵐσ`), given that such an `m` exists
for every simplex.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Lemma 1.34.
Catalogue: ht-con-operator-d-built-from-m-fold-subdivision-homotopies. -/
def subdivisionIndex {X : TopCat.{u}} {ι : Type*} (U : ι → Set X)
    (h : ∀ n (σ : (toSSet.obj X) _⦋n⦌), ∃ m, ∀ v ∈ ((⇑(LinearChain.subdivision
      (convex_stdSimplex ℝ (Fin (n + 1))) (n + 1)))^[m]
        (Finsupp.single (fun i => stdSimplex.vertex i) 1)).support, ∃ j,
      Set.range ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp
        (LinearChain.linearSimplex (convex_stdSimplex ℝ (Fin (n + 1))) v)) ⊆ U j)
    {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) : ℕ :=
  Nat.find (h n σ)

/-- Hatcher's operator `D : Cₙ(X) → Cₙ₊₁(X)`, `Dσ = D_{m(σ)} σ`.
Original citation: Hatcher, Algebraic Topology, §2.1.
See more: Møller, From singular chains to Alexander Duality, Lemma 1.34.
Catalogue: ht-con-operator-d-built-from-m-fold-subdivision-homotopies. -/
def coverSubdivisionOperator {X : TopCat.{u}} {ι : Type*} (U : ι → Set X)
    (h : ∀ n (σ : (toSSet.obj X) _⦋n⦌), ∃ m, ∀ v ∈ ((⇑(LinearChain.subdivision
      (convex_stdSimplex ℝ (Fin (n + 1))) (n + 1)))^[m]
        (Finsupp.single (fun i => stdSimplex.vertex i) 1)).support, ∃ j,
      Set.range ((X.toSSetObjEquiv (op ⦋n⦌) σ).comp
        (LinearChain.linearSimplex (convex_stdSimplex ℝ (Fin (n + 1))) v)) ⊆ U j) (n : ℕ) :
    ((toSSet.obj X).chainComplex R).X n ⟶ ((toSSet.obj X).chainComplex R).X (n + 1) :=
  Cofan.IsColimit.desc ((toSSet.obj X).isColimitChainComplexXCofan R n) fun σ =>
    (toSSet.obj X).ιChainComplex σ ≫
      iteratedSubdivisionHomotopy R X (subdivisionIndex U h σ) n
end TopCat
