/-
Front and back faces of simplices.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Front and back faces of simplices
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section General

variable {R : Type w} [CommRing R] (S : SSet.{u})
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- On any simplicial set, the alternating sum over the faces, applied twice, vanishes: this is
`d ∘ d = 0` for cochains. -/
theorem alternating_faces_sq (n : ℕ) (φ : S _⦋n⦌ → A) (s : S _⦋n + 2⦌) :
    ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) •
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ (S.δ i (S.δ j s)) = 0 := by
  simp only [Finset.smul_sum, ← Finset.sum_product']
  let P := Fin (n + 3) × Fin (n + 2)
  let T : Finset P := Finset.univ.filter (fun ij : P => (ij.1 : ℕ) ≤ (ij.2 : ℕ))
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let f : ∀ ij : P, ij ∈ T → P := fun ij hij =>
    (ij.2.succ, Fin.castLT ij.1 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.2)))
  apply Finset.sum_bij f
  · intro ij hij
    simp only [T, f, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    exact (Nat.lt_succ_of_le hij).not_ge
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg (fun x => (Prod.snd x).val) h
    simp only [f, Fin.val_castLT] at h1 h2
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext h2, Fin.succ_injective _ h1⟩
  · rintro ⟨i', j'⟩ hij'
    simp only [T, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      at hij'
    refine ⟨(Fin.castSucc j', i'.pred ?_), ?_, ?_⟩
    · rintro rfl
      simp at hij'
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
      exact Nat.le_sub_one_of_lt hij'
    · simp [f]
  · rintro ⟨i, j⟩ hij
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    simp only [f, smul_smul, ← neg_smul]
    congr 1
    · simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, mul_one, neg_mul, neg_neg]
      apply mul_comm
    · have H : i ≤ Fin.castSucc j := by
        rw [Fin.le_iff_val_le_val]; simpa using hij
      have := congr_fun (congr_arg (fun g => (ConcreteCategory.hom g : _ → _))
        (CategoryTheory.SimplicialObject.δ_comp_δ'' (X := S) H)) s
      exact congr_arg φ (by simpa using this.symm)

variable {S}

/-- The product of a `p`-cochain `φ` and a `q`-cochain `ψ` as an `n`-cochain, for any `n`:
its value on an `n`-simplex `s` is `m (φ (front p-face of s)) (ψ (back q-face of s))`.  It is the
cup product when `n = p + q`; the extra generality lets the Leibniz rule be stated without
casts between `S _⦋(p + 1) + q⦌` and `S _⦋(p + q) + 1⦌`. -/
def cochainCupAux (m : A →ₗ[R] B →ₗ[R] C) (p q n : ℕ) :
    (S _⦋p⦌ → A) →ₗ[R] (S _⦋q⦌ → B) →ₗ[R] (S _⦋n⦌ → C) :=
  LinearMap.mk₂ R
    (fun φ ψ s => m (φ (S.map (frontFace p n).op s)) (ψ (S.map (backFace q n).op s)))
    (fun φ φ' ψ => by funext s; simp)
    (fun r φ ψ => by funext s; simp)
    (fun φ ψ ψ' => by funext s; simp)
    (fun r φ ψ => by funext s; simp)

/-- The value of the auxiliary cup product on a simplex. -/
theorem cochainCupAux_apply (m : A →ₗ[R] B →ₗ[R] C) (p q n : ℕ) (φ : S _⦋p⦌ → A)
    (ψ : S _⦋q⦌ → B) (s : S _⦋n⦌) :
    cochainCupAux m p q n φ ψ s =
      m (φ (S.map (frontFace p n).op s)) (ψ (S.map (backFace q n).op s)) :=
  rfl

end General

section Singular

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The coboundary of a singular cochain, evaluated on a singular simplex, is the alternating sum
of its values on the faces. -/
theorem singularCoboundary_apply (n : ℕ) (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    singularCoboundary R X A n φ σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) :=
  rfl

/-- The coboundary of a singular coboundary vanishes. -/
theorem singularCoboundary_singularCoboundary (n : ℕ)
    (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A) :
    singularCoboundary R X A (n + 1) (singularCoboundary R X A n φ) = 0 := by
  funext σ
  exact alternating_faces_sq (TopCat.toSSet.obj (TopCat.of X)) n φ σ

/-- A singular cochain is a cocycle when its coboundary vanishes. -/
theorem mem_singularCocycles {n : ℕ} {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A} :
    φ ∈ singularCocyclesB R X A n ↔ singularCoboundary R X A n φ = 0 :=
  Iff.rfl

end Singular

end AlgebraicTopology
