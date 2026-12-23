import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Canon.Algebra.Homology.ChainComplex.Basic

universe u v w w₁ w₂

noncomputable section

open CategoryTheory
open scoped unitInterval Topology

namespace Cube

/-- The face `Iⁿ → Iⁿ⁺¹` inserting `ε` as coordinate `i` (0-indexed): Massey's `Aᵢ₊₁` if `ε = 0`,
`Bᵢ₊₁` if `ε = 1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
def face {n : ℕ} (i : Fin (n + 1)) (ε : I) : C(I^(Fin n), I^(Fin (n + 1))) where
  toFun x := Fin.insertNth i ε x
  continuous_toFun := Continuous.finInsertNth i continuous_const continuous_id

end Cube

namespace CubicalSingular

/-- A singular `n`-cube `T : Iⁿ → X` is *degenerate* if it does not depend on some coordinate
(`T x = T y` whenever `x`, `y` agree off it). No `0`-cube is degenerate.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
def IsDegenerate {X : Type u} [TopologicalSpace X] {n : ℕ} (T : C(I^(Fin n), X)) : Prop :=
  ∃ k : Fin n, ∀ x y : I^(Fin n), (∀ j, j ≠ k → x j = y j) → T x = T y

/-- The sign of the face `(i, ε)`, `i` 0-indexed: `(-1)ⁱ` for `xᵢ = 1`, `-(-1)ⁱ` for `xᵢ = 0`; so
`∂T = Σ_{i=1}^{n} (-1)ⁱ (Aᵢ T − Bᵢ T)` in Massey's 1-indexed faces.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
def faceSign {n : ℕ} (p : Fin (n + 1) × Bool) : ℤ :=
  (-1) ^ (p.1 : ℕ) * if p.2 then 1 else -1

variable (R : Type v) [Ring R] (X : Type u) [TopologicalSpace X]

/-- The boundary `∂ : Qₙ₊₁(X; R) → Qₙ(X; R)` on singular cubes: the signed sum of their faces.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
def boundary (n : ℕ) : (C(I^(Fin (n + 1)), X) →₀ R) →ₗ[R] (C(I^(Fin n), X) →₀ R) :=
  Finsupp.linearCombination R fun T => ∑ p : Fin (n + 1) × Bool,
    faceSign p • Finsupp.single (T.comp (Cube.face p.1 (if p.2 then 1 else 0))) (1 : R)

/-- The submodule `Dₙ(X; R) ⊆ Qₙ(X; R)` spanned by the degenerate singular `n`-cubes.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
def degenerateSubmodule (n : ℕ) : Submodule R (C(I^(Fin n), X) →₀ R) :=
  Finsupp.supported R R {T | IsDegenerate T}

/-- The boundary `Cₙ₊₁ = Qₙ₊₁/Dₙ₊₁ → Cₙ = Qₙ/Dₙ` of normalised cubical chains induced by `∂`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
def normalizedBoundary (n : ℕ) :
    ((C(I^(Fin (n + 1)), X) →₀ R) ⧸ degenerateSubmodule R X (n + 1)) →ₗ[R]
      ((C(I^(Fin n), X) →₀ R) ⧸ degenerateSubmodule R X n) :=
  Submodule.mapQ _ _ (boundary R X n) <| by
    show Finsupp.supported R R {T | IsDegenerate T} ≤ (degenerateSubmodule R X n).comap _
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨T, ⟨k, hk⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, boundary, Finsupp.linearCombination_single,
      one_smul, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i = k
    · subst hi
      have hT : T.comp (Cube.face i 1) = T.comp (Cube.face i 0) := by
        refine ContinuousMap.ext fun x => hk _ _ fun j hj => ?_
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨m, rfl⟩
        exacts [absurd rfl hj,
          by simp only [Cube.face, ContinuousMap.coe_mk, Fin.insertNth_apply_succAbove]]
      rw [hT, ← add_smul, show faceSign (i, true) + faceSign (i, false) = 0 by
        simp only [faceSign, Int.reduceNeg, ↓reduceIte, mul_one, Bool.false_eq_true, mul_neg,
          add_neg_cancel], zero_smul]
      exact zero_mem _
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
      have hdeg : ∀ ε : I, IsDegenerate (T.comp (Cube.face i ε)) := fun ε =>
        ⟨z, fun x y h => hk _ _ fun j hj => by
          rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨m, rfl⟩ <;>
            simp only [Cube.face, ContinuousMap.coe_mk, Fin.insertNth_apply_same,
              Fin.insertNth_apply_succAbove]
          exact h m fun hm => hj (hm ▸ rfl)⟩
      have hmem : ∀ ε : I, Finsupp.single (T.comp (Cube.face i ε)) (1 : R) ∈
          degenerateSubmodule R X n := fun ε => Finsupp.single_mem_supported R (1 : R) (hdeg ε)
      exact add_mem (zsmul_mem (hmem 1) _) (zsmul_mem (hmem 0) _)

/-- Massey's cubical singular chain complex `C_*(X; R)`: `Cₙ = Qₙ/Dₙ`, boundary induced by `∂`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
def chainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R ((C(I^(Fin n), X) →₀ R) ⧸ degenerateSubmodule R X n))
    (fun n => ModuleCat.ofHom (normalizedBoundary R X n)) fun n => by
      have hface : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : I), (Cube.face i a).comp
          (Cube.face j b) = (Cube.face (i.succAbove j) b).comp (Cube.face (j.predAbove i) a) := by
        refine fun i j a b => ContinuousMap.ext fun x => funext fun k => ?_
        simp only [ContinuousMap.comp_apply, Cube.face, ContinuousMap.coe_mk]
        rcases Fin.eq_self_or_eq_succAbove (i.succAbove j) k with rfl | ⟨m, rfl⟩
        · simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        rcases Fin.eq_self_or_eq_succAbove (j.predAbove i) m with rfl | ⟨l, rfl⟩ <;>
          simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        · rw [Fin.succAbove_succAbove_predAbove, Fin.insertNth_apply_same]
        · rw [Fin.succAbove_succAbove_succAbove_predAbove]
          simp only [Fin.insertNth_apply_succAbove]
      have hsign (i : Fin (n + 2)) (j : Fin (n + 1)) (ε δ : Bool) : faceSign (i.succAbove j, δ)
          * faceSign (j.predAbove i, ε) = -(faceSign (i, ε) * faceSign (j, δ)) := by
        have hv : (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 = i + j ∨
            (i : ℕ) + j + 1 = (i.succAbove j : ℕ) + (j.predAbove i : ℕ) := by
          simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val,
            Fin.val_pred, Fin.coe_castPred, dite_eq_ite, apply_ite Fin.val, Fin.val_succ]
          split_ifs <;> omega
        have hp : (-1 : ℤ) ^ (i.succAbove j : ℕ) * (-1) ^ (j.predAbove i : ℕ) =
            -((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ)) := by
          rw [← pow_add, ← pow_add]; rcases hv with hv | hv <;> rw [← hv, pow_succ] <;> ring
        simp only [faceSign]
        linear_combination (if δ then (1 : ℤ) else -1) * (if ε then 1 else -1) * hp
      have key : (boundary R X n).comp (boundary R X (n + 1)) = 0 := by
        refine Finsupp.lhom_ext' fun T => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_comp,
          LinearMap.zero_apply, boundary, Finsupp.linearCombination_single, one_smul, map_sum,
          map_zsmul, Finset.smul_sum, smul_smul]
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_involution (fun a _ => ((a.1.1.succAbove a.2.1, a.2.2),
          (a.2.1.predAbove a.1.1, a.1.2))) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
        · rintro ⟨⟨i, ε⟩, j, δ⟩ -; dsimp only
          rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ← hface, ← add_smul,
            hsign, add_neg_cancel, zero_smul]
        · exact fun ⟨⟨i, _⟩, j, _⟩ _ _ h => Fin.succAbove_ne i j (congrArg (fun a => a.1.1) h)
        · rintro ⟨⟨i, ε⟩, j, δ⟩ -
          simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
      refine ModuleCat.hom_ext (Submodule.linearMap_qext _ ?_)
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero, normalizedBoundary]
      rw [LinearMap.comp_assoc, Submodule.mapQ_mkQ, ← LinearMap.comp_assoc, Submodule.mapQ_mkQ,
        LinearMap.comp_assoc, key, LinearMap.comp_zero, LinearMap.zero_comp]

/-- Cubical singular homology `Hₙ(X; R)`: the homology in degree `n` of `C_*(X; R)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.4.
See more: Friedl, Algebraic topology I-VI; Miller, Lectures on Algebraic Topology.
Catalogue: ht-con-cubical-singular-homology. -/
abbrev homology (n : ℕ) : ModuleCat.{max u v} R :=
  (chainComplex R X).homology n

end CubicalSingular

/-- An augmented chain complex over `R`: a complex `C` with a chain map to `R[0]`, i.e. `ε : C₀ → R`
with `ε ∘ ∂₁ = 0`; morphisms commute with the augmentations.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §2.7.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §80.7, Definitions before Theorem 80.16;
Friedman, Singular intersection homology, Definition 4.3.18; Rognes, Lecture Notes on Algebraic
Topology II.
Catalogue: ht-def-free-functor-acyclic-models. -/
abbrev ChainComplex.Augmented (R : Type w) [Ring R] :=
  Over ((ChainComplex.single₀ (ModuleCat.{w} R)).obj (ModuleCat.of R R))

/-- An augmented chain complex `(C, ε)` is *acyclic* if `⋯ → C₁ → C₀ → R → 0` is exact:
`Hₙ(C) = 0` for `n ≥ 1`, `ker ε = im ∂₁` (so `ε` induces `H₀(C) ≅ R`), and `ε` is onto.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §2.7.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §80.7, Definitions before Theorem 80.16;
Friedman, Singular intersection homology, Definition 4.3.18; Rognes, Lecture Notes on Algebraic
Topology II.
Catalogue: ht-def-acyclic-functor-acyclic-models. -/
def ChainComplex.Augmented.IsAcyclic {R : Type w} [Ring R] (C : ChainComplex.Augmented R) : Prop :=
  (∀ n : ℕ, C.left.cycleSubmodule (n + 1) ≤ C.left.boundarySubmodule (n + 1)) ∧
    LinearMap.ker (C.hom.f 0).hom ≤ C.left.boundarySubmodule 0 ∧
      Function.Surjective (C.hom.f 0).hom

namespace CategoryTheory.ObjectProperty

variable {A : Type w₁} [Category.{w₂} A] {R : Type w} [Ring R]

/-- `F : A ⥤` augmented complexes is *free* on the models `M` if for each `q` there are `B_q(N) ⊆
F_q(N)`, `N ∈ M`, such that for every `X` the `F_q(u)(b)`, `u : N ⟶ X`, form a basis of `F_q(X)`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §2.7.1.
See more: Friedl, Algebraic topology I-VI, §80.7.
Catalogue: ht-def-free-functor-acyclic-models. -/
def IsFreeFunctor (M : ObjectProperty A) (F : A ⥤ ChainComplex.Augmented R) : Prop :=
  ∀ q : ℕ, ∃ B : ∀ N : Subtype M, Set ((F.obj N).left.X q), ∀ X : A,
    LinearIndependent R (fun p : Σ (N : Subtype M) (_ : B N), ((N : A) ⟶ X) =>
        ((F.map p.2.2).left.f q).hom p.2.1) ∧
      Submodule.span R (Set.range fun p : Σ (N : Subtype M) (_ : B N), ((N : A) ⟶ X) =>
        ((F.map p.2.2).left.f q).hom p.2.1) = ⊤

/-- `F : A ⥤` augmented complexes is *acyclic* on the models `M` if `F(N)` is acyclic for `N ∈ M`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §2.7.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §80.7, Definitions before Theorem 80.16;
Friedman, Singular intersection homology, Definition 4.3.18; Rognes, Lecture Notes on Algebraic
Topology II.
Catalogue: ht-def-acyclic-functor-acyclic-models. -/
def IsAcyclicFunctor (M : ObjectProperty A) (F : A ⥤ ChainComplex.Augmented R) : Prop :=
  ∀ N : A, M N → (F.obj N).IsAcyclic

end CategoryTheory.ObjectProperty
