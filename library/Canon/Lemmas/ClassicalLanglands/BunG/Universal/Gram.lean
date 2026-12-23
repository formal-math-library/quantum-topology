/-
The Gram matrix of sections of a self-dual bundle of a family of torsors.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.Frame
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.Comodule.Dual
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Gram matrices of sections

A comatrix `c` with a permutation `σ` satisfying `∑ l, c i l * c j (σ l) = δ j (σ i)` has a
bundle of rows with the invariant pairing `∑ l, x l * y (σ l)`. Sections `v` of a twist then have
a Gram matrix over each chart, and when they generate the bundle it is the image of the Gram
matrix; so a generated bundle is described by a matrix of functions. The comatrix of a faithful
representation and its dual together is of this kind.

* `HopfAlgebra.IsSelfPairing`, `HopfAlgebra.exists_isSelfPairing_adjoin_eq_top`: such comatrices.
* `HopfAlgebra.AffineTorsor.exists_algebraMap_eq_pairing`: the pairing takes values in the base.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGenerating`,
  `ClassicalLanglands.BunG.TwoChartTorsor.IsGram`: generating sections and their Gram matrices.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra

/-- The permutation `σ` pairs the representation of the matrix of coefficients `c` with
itself. -/
def IsSelfPairing {H : Type*} [CommRing H] {n : ℕ} (c : Fin n → Fin n → H)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ∑ l, c i l * c j (σ l) = if j = σ i then 1 else 0

/-- If the entries of a matrix of coefficients generate, so do those of a self-paired one. -/
theorem exists_isSelfPairing_adjoin_eq_top {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    ∃ (N : ℕ) (c' : Fin N → Fin N → H) (σ : Equiv.Perm (Fin N)),
      FDComod.IsComatrix (k := k) c' ∧ IsSelfPairing c' σ ∧
        Algebra.adjoin k (Set.range fun p : Fin N × Fin N ↦ c' p.1 p.2) = ⊤ := by
  classical
  let d : Fin n → Fin n → H := fun i j ↦ HopfAlgebra.antipode k (c j i)
  have hd : FDComod.IsComatrix (k := k) d := hc.transpose_antipode
  let e : Fin (n + n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let B : Fin n ⊕ Fin n → Fin n ⊕ Fin n → H := fun p q ↦ Matrix.fromBlocks (Matrix.of c) 0 0 (Matrix.of d) p q
  refine ⟨n + n, fun i j ↦ B (e i) (e j), e.trans ((Equiv.sumComm _ _).trans e.symm),
    ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun i j ↦ ?_, ?_⟩
  · rw [← e.symm.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.apply_symm_apply]
    rcases e i with p | p <;> rcases e j with q | q <;>
      simp [B, hc.1, hd.1]
  · have h : i = j ↔ e i = e j := e.injective.eq_iff.symm
    simp only [h]
    rcases e i with p | p <;> rcases e j with q | q <;> simp [B, hc.2, hd.2]
  · rw [← e.symm.sum_comp, Fintype.sum_sum_type]
    have h : j = (e.trans ((Equiv.sumComm _ _).trans e.symm)) i ↔ e j = (e i).swap := by
      rw [← e.injective.eq_iff]
      simp
    rw [if_congr h rfl rfl]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rcases e i with p | p <;> rcases e j with q | q
    · simp [B]
    · simp [B, d, hc.sum_mul_antipode p q, eq_comm]
    · simp [B, d, mul_comm (HopfAlgebra.antipode k _), hc.sum_mul_antipode q p]
    · simp [B]
  · refine eq_top_iff.2 (htop ▸ Algebra.adjoin_mono ?_)
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨(e.symm (.inl i), e.symm (.inl j)), by simp [B]⟩

namespace AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}

/-- The pairing of two sections is a function on the base. -/
theorem exists_algebraMap_eq_pairing (P : AffineTorsor k H B) (hσ : IsSelfPairing c σ)
    (x y : P.rows c) :
    ∃ b : B, algebraMap B P b = ∑ l, (x : Fin n → P) l * (y : Fin n → P) (σ l) := by
  classical
  refine P.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.mpr ?_)
  have hx := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2
  have hy := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 y.2
  rw [map_sum]
  simp only [P.isAlgebraCoaction.coact_mul, hx, hy, Algebra.TensorProduct.sum_tmul_mul_sum_tmul]
  rw [Finset.sum_comm, sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← tmul_sum, hσ i, tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end AffineTorsor

end HopfAlgebra

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
  {c : Fin n → Fin n → H} {a : ℕ}

/-- The sections generate the bundle over both charts. -/
def IsGenerating (T : TwoChartTorsor H C R) (v : Fin a → T.P₀.rows c × T.P₁.rows c) : Prop :=
  Submodule.span (R ⊗[k] C.A₀) (Set.range fun i ↦ (v i).1) = ⊤ ∧
    Submodule.span (R ⊗[k] C.A₁) (Set.range fun i ↦ (v i).2) = ⊤

/-- The matrices of the pairings of a family of sections over the two charts. -/
def IsGram (T : TwoChartTorsor H C R) (σ : Equiv.Perm (Fin n))
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) (G₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀))
    (G₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)) : Prop :=
  (∀ i j, algebraMap (R ⊗[k] C.A₀) T.P₀ (G₀ i j) =
      ∑ l, ((v i).1 : Fin n → T.P₀) l * ((v j).1 : Fin n → T.P₀) (σ l)) ∧
    ∀ i j, algebraMap (R ⊗[k] C.A₁) T.P₁ (G₁ i j) =
      ∑ l, ((v i).2 : Fin n → T.P₁) l * ((v j).2 : Fin n → T.P₁) (σ l)

/-- Sections have Gram matrices. -/
theorem exists_isGram (T : TwoChartTorsor H C R) {σ : Equiv.Perm (Fin n)}
    (hσ : HopfAlgebra.IsSelfPairing c σ) (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    ∃ G₀ G₁, T.IsGram σ v G₀ G₁ := by
  choose g₀ hg₀ using fun i j ↦ T.P₀.exists_algebraMap_eq_pairing hσ (v i).1 (v j).1
  choose g₁ hg₁ using fun i j ↦ T.P₁.exists_algebraMap_eq_pairing hσ (v i).2 (v j).2
  exact ⟨Matrix.of g₀, Matrix.of g₁, fun i j ↦ hg₀ i j, fun i j ↦ hg₁ i j⟩

/-- A map of families maps Gram matrices. -/
theorem IsGram.map {R' : Type u} [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} (h : Hom f T T')
    {σ : Equiv.Perm (Fin n)} {v : Fin a → T.P₀.rows c × T.P₁.rows c} {G₀ G₁}
    (hG : T.IsGram σ v G₀ G₁) :
    T'.IsGram σ (fun i ↦ h.mapPair (v i))
      (G₀.map (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)))
      (G₁.map (Algebra.TensorProduct.map f (AlgHom.id k C.A₁))) := by
  constructor <;> intro i j
  · rw [Matrix.map_apply, ← h.map_algebraMap₀, hG.1 i j, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ map_mul h.map₀ _ _
  · rw [Matrix.map_apply, ← h.map_algebraMap₁, hG.2 i j, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ map_mul h.map₁ _ _

end ClassicalLanglands.BunG.TwoChartTorsor
