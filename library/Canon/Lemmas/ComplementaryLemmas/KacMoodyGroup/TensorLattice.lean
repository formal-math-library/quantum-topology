import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Bilinear
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Extend
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Matrix entries of tensor products

The matrix entries of the tensor product of two integrable lattices over the extended root datum are
the products of the entries of the factors.
-/

noncomputable section

open Finsupp TensorProduct

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice

/-- The matrix entries of the divided powers on a tensor product. -/
lemma tensor_repr {k : Type*} [CommRing k] {I : Type*} {A : Matrix I I ℤ} {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {a : DividedAction k A V}
    {b : DividedAction k A W} {l m : I → ℤ} {B C : Type*} (β : GradedBasis a l B)
    (γ : GradedBasis b m C) (s : ℤˣ) (i : I) (n : ℕ) (p q : B × C) :
    (β.tensor γ).basis.repr ((a.tensor b).op s i n ((β.tensor γ).basis p)) q =
      ∑ r ∈ Finset.antidiagonal n, β.basis.repr (a.op s i r.1 (β.basis p.1)) q.1 *
        γ.basis.repr (b.op s i r.2 (γ.basis p.2)) q.2 := by
  have h1 : (a.tensor b).op s i n ((β.tensor γ).basis p) =
      ∑ r ∈ Finset.antidiagonal n,
        a.op s i r.1 (β.basis p.1) ⊗ₜ[k] b.op s i r.2 (γ.basis p.2) := by
    change a.tensorOp b s i n ((β.basis.tensorProduct γ.basis) p) = _
    rw [Module.Basis.tensorProduct_apply']
    exact LinearMap.sum_apply _ _ _
  rw [h1, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine (Module.Basis.tensorProduct_repr_tmul_apply β.basis γ.basis _ _ _ _).trans ?_
  rw [smul_eq_mul, mul_comm]

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X}

/-- The matrix entries of an integral operator over a ring. -/
lemma baseChange_apply {R B : Type*} [CommRing R] (φ : (B →₀ ℤ) →ₗ[ℤ] B →₀ ℤ) (b b' : B) :
    baseChange R φ (single b 1) b' = φ (single b 1) b' := by
  rw [baseChange_single, ofInt_apply]

/-- The simple roots of the extended root datum. -/
lemma linearCombination_extend_root (d : I →₀ ℤ) :
    linearCombination ℤ (extend D).root d = (linearCombination ℤ D.root d, 0) := by
  induction d using Finsupp.induction_linear with
  | zero => exact (map_zero _).trans (Prod.ext (map_zero _).symm rfl)
  | add d e hd he => rw [map_add, hd, he, map_add, Prod.mk_add_mk, add_zero]
  | single i c =>
    rw [linearCombination_single, linearCombination_single]
    exact Prod.ext rfl (smul_zero c)

variable {V W : Type*} [AddCommGroup V] {_ : Module ℤ V} [AddCommGroup W] {_ : Module ℤ W}
  {a : DividedAction ℤ D.cartan V} {b : DividedAction ℤ D.cartan W} {l m : I → ℤ} {B C : Type}
  (β : GradedBasis a l B) (γ : GradedBasis b m C) {y z : X × ℤ} {x : X}
  (hy : ∀ i, (extend D).coroot i y = l i) (hz : ∀ i, (extend D).coroot i z = m i)
  (hx : ∀ i, D.coroot i x = (l + m) i)

/-- The matrix entries of the divided powers on a tensor product. -/
lemma tensor_divPow_apply (s : ℤˣ) (i : I) (n : ℕ) (p q : B × C) :
    ((β.tensor γ).toIntegrableLattice hx).divPow s i n (single p 1) q =
      ∑ r ∈ Finset.antidiagonal n,
        (β.toIntegrableLattice (D := extend D) hy).divPow s i r.1 (single p.1 1) q.1 *
          (γ.toIntegrableLattice (D := extend D) hz).divPow s i r.2 (single p.2 1) q.2 := by
  refine (DFunLike.congr_fun (GradedBasis.conj_single _ _ _) _).trans
    ((tensor_repr β γ s i n p q).trans (Finset.sum_congr rfl fun r _ ↦ ?_))
  exact congrArg₂ (· * ·) (DFunLike.congr_fun (GradedBasis.conj_single β.basis _ p.1) q.1).symm
    (DFunLike.congr_fun (GradedBasis.conj_single γ.basis _ p.2) q.2).symm

/-- The matrix entries of the tensor product of two integrable lattices over the extended root datum
are the products of the entries of the factors. -/
theorem rep_tensor (h : y + z = (x, 0)) {g' : (extend D).MinimalKacMoodyGroup ℚ}
    {g : D.MinimalKacMoodyGroup ℚ} (hg : Lifts g' g) (p q : B × C) :
    MinimalKacMoody.rep ℚ ((β.tensor γ).toIntegrableLattice hx) g (single p 1) q =
      MinimalKacMoody.rep ℚ (β.toIntegrableLattice (D := extend D) hy) g' (single p.1 1) q.1 *
        MinimalKacMoody.rep ℚ (γ.toIntegrableLattice (D := extend D) hz) g' (single p.2 1) q.2 := by
  set L := β.toIntegrableLattice (D := extend D) hy
  set M := γ.toIntegrableLattice (D := extend D) hz
  set N := (β.tensor γ).toIntegrableLattice hx
  let j (p : B × C) : Vectors (extend D) := ⟨extendLattice N, p⟩
  have hj : Function.Injective j := fun _ _ h ↦
    sigma_mk_injective (β := fun K : IntegrableLattice (extend D) ↦ K.basis) h
  let T : (B →₀ ℚ) →ₗ[ℚ] (C →₀ ℚ) →ₗ[ℚ] Vectors (extend D) →₀ ℚ :=
    (TensorProduct.mk ℚ _ _).compr₂ (lmapDomain ℚ ℚ j ∘ₗ
      (finsuppTensorFinsupp' ℚ B C).toLinearMap)
  have hT (u : B →₀ ℚ) (v : C →₀ ℚ) (q : B × C) : T u v (j q) = u q.1 * v q.2 :=
    (mapDomain_apply hj _ q).trans (finsuppTensorFinsupp'_apply_apply ℚ B C u v _ _)
  have h1 (p : B × C) : T (single p.1 1) (single p.2 1) = single (j p) 1 := by
    change mapDomain j (finsuppTensorFinsupp' ℚ B C (single p.1 1 ⊗ₜ[ℚ] single p.2 1)) = _
    rw [finsuppTensorFinsupp'_single_tmul_single, mapDomain_single, one_mul]
  have h2 (s : ℤˣ) (i : I) (n : ℕ) (y : B) (z : C) :
      (chevalley (extend D) ℚ s i).op n (T (single y 1) (single z 1)) =
        ∑ r ∈ Finset.antidiagonal n, T (baseChange ℚ (L.divPow s i r.1) (single y 1))
          (baseChange ℚ (M.divPow s i r.2) (single z 1)) := by
    rw [h1 (y, z)]
    refine (sigmaMap_single (fun K : IntegrableLattice (extend D) ↦
      baseChange ℚ (K.divPow s i n)) ⟨extendLattice N, (y, z)⟩).trans ?_
    have h3 (r : ℕ × ℕ) : T (baseChange ℚ (L.divPow s i r.1) (single y 1))
        (baseChange ℚ (M.divPow s i r.2) (single z 1)) = mapDomain j
          (finsuppTensorFinsupp' ℚ B C (baseChange ℚ (L.divPow s i r.1) (single y 1) ⊗ₜ[ℚ]
            baseChange ℚ (M.divPow s i r.2) (single z 1))) := rfl
    simp only [h3]
    rw [← mapDomain_finsetSum]
    refine congrArg (mapDomain j) (Finsupp.ext fun q ↦ ?_)
    refine (baseChange_apply (N.divPow s i n) (y, z) q).trans ((congrArg (Int.cast : ℤ → ℚ)
      (tensor_divPow_apply β γ hy hz hx s i n (y, z) q)).trans ?_)
    refine Eq.trans ?_ (Finsupp.finsetSum_apply _ _ q).symm
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Int.cast_mul]
    exact ((finsuppTensorFinsupp'_apply_apply ℚ B C _ _ _ _).trans (congrArg₂ (· * ·)
      (baseChange_apply (L.divPow s i r.1) y q.1) (baseChange_apply (M.divPow s i r.2) z q.2))).symm
  have h4 := action_bilinear (L := L) (M := M) (Ψ := T) h2 (fun y' z' p hp ↦ ?_) g' (single p.1 1)
    (single p.2 1)
  · rw [← hg N]
    refine (sigmaEnd_apply (fun K : IntegrableLattice (extend D) ↦ MinimalKacMoody.rep ℚ K g')
      (extendLattice N) p q).symm.trans ?_
    exact (congrArg (fun w ↦ (action (extend D) ℚ g' : Operators (extend D) ℚ) w (j q))
      (h1 p).symm).trans ((DFunLike.congr_fun h4 _).trans (hT _ _ q))
  · have hp' : single (j (y', z')) (1 : ℚ) p ≠ 0 := fun h' ↦
      hp ((DFunLike.congr_fun (h1 (y', z')) p).trans h')
    obtain rfl := (single_apply_ne_zero.1 hp').1
    change (x + linearCombination ℤ D.root (β.degree y' + γ.degree z'), (0 : ℤ)) =
      (y + linearCombination ℤ (extend D).root (β.degree y')) +
        (z + linearCombination ℤ (extend D).root (γ.degree z'))
    rw [add_add_add_comm, h, ← map_add, linearCombination_extend_root]
    exact Prod.ext rfl (add_zero _).symm

end ComplementaryLemmas.KacMoodyGroup
