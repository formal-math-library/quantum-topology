/-
Primitives of the kernel of the residual fields for exact changes of the representatives.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossPeriods
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Primitives of changes of the kernel

A change of the representatives of one part by derivatives changes the kernel by the derivative of
the sum of products of the primitives with the representatives of the other part.  For changes of
both parts the two sums so obtained from one primitive differ by a derivative.

## Main definitions

* `FieldTheoryResults.BV.firstPrimitive`, `FieldTheoryResults.BV.secondPrimitive`: the two sums.
* `FieldTheoryResults.BV.middlePrimitive`: the product of the two primitives.

## Main results

* `FieldTheoryResults.BV.extDeriv_firstPrimitive`, `FieldTheoryResults.BV.extDeriv_secondPrimitive`: the derivatives.
* `FieldTheoryResults.BV.secondPrimitive_sub_firstPrimitive`: the difference of the sums.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- Forms on `M` that pull back to zero on `∂₁M`. -/
abbrev formsA (P : PolarisedManifold n) (q : ℕ) :=
  relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q

/-- Forms on `M` that pull back to zero on `∂₂M`. -/
abbrev formsB (P : PolarisedManifold n) (q : ℕ) :=
  relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q

/-- Smooth forms on pairs with the conditions at all pairs. -/
abbrev pairForms (P : PolarisedManifold n) (q : ℕ) : Submodule ℝ (P.PairForm q) :=
  smoothFormsOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart)) univ q

theorem isSmoothForm_of_mem_pairForms {q : ℕ} {η : P.PairForm q} (h : η ∈ pairForms P q) :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η :=
  isSmoothForm_of_forall_contDiffWithinAt fun z => (h z (mem_univ z)).1

/-- Products of forms with the conditions have the conditions. -/
theorem externalWedge_mem_pairForms {i j q : ℕ} (h : i + j = q) (a : formsA P i)
    (b : formsB P j) : castForm h (externalWedge a.1 b.1) ∈ pairForms P q := by
  subst h
  exact fun z _ => ⟨(isSmoothForm_externalWedge a.2.1 b.2.1).contDiffWithinAt z,
    externalWedge_mem_productTangentialZero a.1 b.1 z
      (((mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1 a.2 z.1
        (mem_univ _)).2)
      (((mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1 b.2 z.2
        (mem_univ _)).2)⟩

variable {r : Fin (n + 2) → ℕ}

/-- Products of primitives for the first factor with forms for the second, with the signs of the
kernel. -/
def firstPrimitive (a : ∀ p : Fin (n + 1), Fin (r p.succ) → formsA P p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) : P.PairForm n :=
  ∑ p : Fin (n + 1), (-1 : ℝ) ^ (n + (n + 1) * (p.succ : ℕ)) •
    ∑ i, castForm (show (p : ℕ) + (n + 1 - (p.succ : ℕ)) = n by simp; omega)
      (externalWedge (a p i).1 (β p.succ i).1.1)

/-- Products of forms for the first factor with primitives for the second, with the signs of the
kernel and of the exchange. -/
def secondPrimitive (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (b : ∀ p : Fin (n + 1), Fin (r p.castSucc) → formsB P (n - p)) : P.PairForm n :=
  ∑ p : Fin (n + 1), (-1 : ℝ) ^ (n + (n + 1) * (p.castSucc : ℕ) + p) •
    ∑ i, castForm (show (p.castSucc : ℕ) + (n - p) = n by simp; omega)
      (externalWedge (α p.castSucc i).1.1 (b p i).1)

theorem firstPrimitive_mem (a : ∀ p : Fin (n + 1), Fin (r p.succ) → formsA P p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) :
    firstPrimitive a β ∈ pairForms P n :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ =>
    externalWedge_mem_pairForms _ (a p i) (β p.succ i).1

theorem secondPrimitive_mem (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (b : ∀ p : Fin (n + 1), Fin (r p.castSucc) → formsB P (n - p)) :
    secondPrimitive α b ∈ pairForms P n :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ =>
    externalWedge_mem_pairForms _ (α p.castSucc i).1 (b p i)

/-- Renaming the degree and then differentiating. -/
theorem extDeriv_castForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {i j : ℕ} (h : i = j)
    (η : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ) :
    Manifold.extDeriv I (castForm h η) =
      castForm (congrArg (· + 1) h) (Manifold.extDeriv I η) := by
  subst h
  rfl

/-- The derivative of a finite sum of smooth forms. -/
theorem extDeriv_sum {q : ℕ} {ι : Type*} (s : Finset ι) {f : ι → P.PairForm q}
    (h : ∀ i ∈ s, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (f i)) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (∑ i ∈ s, f i) =
      ∑ i ∈ s, Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (f i) := by
  funext z
  rw [Finset.sum_apply,
    Manifold.extDeriv_sum_apply s (U := univ) (fun i hi => (h i hi).isSmoothFormOn univ) (mem_univ z)]

/-- The derivative of a signed combination of products. -/
theorem extDeriv_signedSum {q : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ j, Fintype (ι j)]
    (c : J → ℝ) {f : ∀ j, ι j → P.PairForm q} (h : ∀ j i, f j i ∈ pairForms P q) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (∑ j, c j • ∑ i, f j i) =
      ∑ j, c j • ∑ i, Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (f j i) := by
  rw [extDeriv_sum _ fun j _ => isSmoothForm_of_mem_pairForms
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => h j i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Manifold.extDeriv_smul, extDeriv_sum _ fun i _ => isSmoothForm_of_mem_pairForms (h j i)]

/-- A renamed degree of the second factor. -/
theorem externalWedge_castForm {i j j' : ℕ} (h : j = j')
    (θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) :
    externalWedge θ (castForm h φ) = castForm (congrArg (i + ·) h) (externalWedge θ φ) := by
  subst h
  rfl

/-- An external product with zero. -/
theorem externalWedge_zero_right {i j : ℕ}
    (θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ) :
    externalWedge θ (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ),
    externalWedge_smul_right, zero_smul]

/-- Renaming the degree of zero. -/
theorem castForm_zero {i j : ℕ} (h : i = j) : castForm h (0 : P.PairForm i) = 0 := by
  subst h
  rfl

/-- The derivative of a product with a closed first factor. -/
theorem extDeriv_externalWedge_of_closed {i j : ℕ}
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ) (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ)
    (hd : Manifold.extDeriv (𝓡∂ (n + 1)) θ = 0) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (externalWedge θ φ) =
      (-1 : ℝ) ^ i • externalWedge θ (Manifold.extDeriv (𝓡∂ (n + 1)) φ) := by
  rw [extDeriv_externalWedge hθ hφ, hd, externalWedge_zero_left]
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, castForm_apply]
  exact zero_add _

/-- **The derivative of the first sum.** -/
theorem extDeriv_firstPrimitive {a : ∀ p : Fin (n + 1), Fin (r p.succ) → formsA P p}
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p))
    {α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p} (h₀ : ∀ i, α 0 i = 0)
    (hd : ∀ (p : Fin (n + 1)) i,
      Manifold.extDeriv (𝓡∂ (n + 1)) (a p i).1 = (α p.succ i).1.1) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (firstPrimitive a β) = crossForm α β := by
  rw [firstPrimitive, extDeriv_signedSum _ fun p i =>
    externalWedge_mem_pairForms _ (a p i) (β p.succ i).1, crossForm]
  rw [Fin.sum_univ_succ (n := n + 1)]
  have hz : ∀ i : Fin (r 0), castForm (show ((0 : Fin (n + 2)) : ℕ) + (n + 1 - (0 : Fin (n + 2))) =
      n + 1 by omega) (externalWedge (α 0 i).1.1 (β 0 i).1.1) = 0 := fun i => by
    rw [h₀ i]
    exact (congrArg (castForm _) (externalWedge_zero_left _)).trans (castForm_zero _)
  rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_const_zero, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [extDeriv_castForm, extDeriv_externalWedge (a p i).2.1 (β p.succ i).1.2.1,
    show Manifold.extDeriv (𝓡∂ (n + 1)) (β p.succ i).1.1 = 0 from
      LinearMap.mem_ker.1 (β p.succ i).2, externalWedge_zero_right, smul_zero, add_zero,
    castForm_castForm, hd]

/-- **The derivative of the second sum.** -/
theorem extDeriv_secondPrimitive (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    {b : ∀ p : Fin (n + 1), Fin (r p.castSucc) → formsB P (n - p)}
    {β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)}
    (h₁ : ∀ i, β (Fin.last (n + 1)) i = 0)
    (hd : ∀ (p : Fin (n + 1)) i, castForm (show n - (p : ℕ) + 1 = n + 1 - (p.castSucc : ℕ) by
        simp; omega) (Manifold.extDeriv (𝓡∂ (n + 1)) (b p i).1) = (β p.castSucc i).1.1) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (secondPrimitive α b) = crossForm α β := by
  rw [secondPrimitive, extDeriv_signedSum
    (f := fun (p : Fin (n + 1)) (i : Fin (r p.castSucc)) =>
      castForm (show (p.castSucc : ℕ) + (n - p) = n by simp; omega)
      (externalWedge (α p.castSucc i).1.1 (b p i).1))
    _ fun p i => externalWedge_mem_pairForms _ (α p.castSucc i).1 (b p i), crossForm]
  rw [Fin.sum_univ_castSucc (n := n + 1)]
  have hz : ∀ i : Fin (r (Fin.last (n + 1))), castForm (show ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) +
      (n + 1 - (Fin.last (n + 1) : Fin (n + 2))) = n + 1 by simp) (externalWedge
        (α (Fin.last (n + 1)) i).1.1 (β (Fin.last (n + 1)) i).1.1) = 0 := fun i => by
    rw [h₁ i]
    exact (congrArg (castForm _) (externalWedge_zero_right _)).trans (castForm_zero _)
  rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_const_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extDeriv_castForm, extDeriv_externalWedge_of_closed (α p.castSucc i).1.2.1 (b p i).2.1
      (LinearMap.mem_ker.1 (α p.castSucc i).2),
    ← hd, externalWedge_castForm, castForm_castForm, castForm_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [← pow_add, add_assoc, Fin.val_castSucc, ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow,
    mul_one]

/-- The product of the two primitives, with the signs of the second sum. -/
def middlePrimitive {m : ℕ} {P : PolarisedManifold (m + 1)} {r : Fin (m + 1 + 2) → ℕ}
    (a : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → formsA P p)
    (b : ∀ p : Fin (m + 1 + 1), Fin (r p.castSucc) → formsB P (m + 1 - p)) : P.PairForm m :=
  ∑ k : Fin (m + 1), (-1 : ℝ) ^ (m + 1 + (m + 1 + 1) * (k.succ.castSucc : ℕ) + (k.succ : ℕ)) •
    ∑ i, castForm (show (k.castSucc : ℕ) + (m + 1 - (k.succ : ℕ)) = m by simp; omega)
      (externalWedge (a k.castSucc i).1 (b k.succ i).1)

theorem middlePrimitive_mem {m : ℕ} {P : PolarisedManifold (m + 1)} {r : Fin (m + 1 + 2) → ℕ}
    (a : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → formsA P p)
    (b : ∀ p : Fin (m + 1 + 1), Fin (r p.castSucc) → formsB P (m + 1 - p)) :
    middlePrimitive a b ∈ pairForms P m :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun i _ =>
    externalWedge_mem_pairForms _ (a k.castSucc i) (b k.succ i)

/-- Both parts of the derivative of one product. -/
theorem sub_eq_extDeriv_externalWedge {i j j' q : ℕ} (θ : formsA P i) (φ : formsB P j) (c c' : ℝ)
    (hc : c' = -(c * (-1) ^ i))
    {dθ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (i + 1)]→L[ℝ] ℝ}
    (hθ : Manifold.extDeriv (𝓡∂ (n + 1)) θ.1 = dθ)
    {dφ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j']→L[ℝ] ℝ}
    (hj : j + 1 = j') (hφ : castForm hj (Manifold.extDeriv (𝓡∂ (n + 1)) φ.1) = dφ)
    {h : i + j = q} (h₁ : i + 1 + j = q + 1) (h₂ : i + j' = q + 1) :
    c • castForm h₁ (externalWedge dθ φ.1) - c' • castForm h₂ (externalWedge θ.1 dφ) =
      c • Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (castForm h (externalWedge θ.1 φ.1)) := by
  subst h hj hθ hφ hc
  rw [extDeriv_castForm, extDeriv_externalWedge θ.2.1 φ.2.1, externalWedge_castForm]
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, castForm_apply,
    smul_eq_mul]
  ring_nf
  rfl

/-- **The two sums differ by a derivative.** -/
theorem secondPrimitive_sub_firstPrimitive {m : ℕ} {P : PolarisedManifold (m + 1)}
    {r : Fin (m + 1 + 2) → ℕ} {a : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → formsA P p}
    {b : ∀ p : Fin (m + 1 + 1), Fin (r p.castSucc) → formsB P (m + 1 - p)}
    {α : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedA p}
    {β : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedB (m + 1 + 1 - p)}
    (h₀ : ∀ i, α 0 i = 0)
    (ha : ∀ (p : Fin (m + 1 + 1)) i,
      Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (a p i).1 = (α p.succ i).1.1)
    (h₁ : ∀ i, β (Fin.last (m + 1 + 1)) i = 0)
    (hb : ∀ (p : Fin (m + 1 + 1)) i,
      castForm (show m + 1 - (p : ℕ) + 1 = m + 1 + 1 - (p.castSucc : ℕ) by simp; omega)
        (Manifold.extDeriv (𝓡∂ (m + 1 + 1)) (b p i).1) = (β p.castSucc i).1.1) :
    secondPrimitive α b - firstPrimitive a β =
      Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (middlePrimitive a b) := by
  rw [middlePrimitive, extDeriv_signedSum
    (f := fun (k : Fin (m + 1)) (i : Fin (r k.castSucc.succ)) =>
      castForm (show (k.castSucc : ℕ) + (m + 1 - (k.succ : ℕ)) = m by simp; omega)
        (externalWedge (a k.castSucc i).1 (b k.succ i).1))
    _ fun k i => externalWedge_mem_pairForms _ (a k.castSucc i) (b k.succ i)]
  rw [secondPrimitive, firstPrimitive, Fin.sum_univ_succ (n := m + 1),
    Fin.sum_univ_castSucc (n := m + 1)]
  have hz₀ : (-1 : ℝ) ^ (m + 1 + (m + 1 + 1) * ((0 : Fin (m + 1 + 1)).castSucc : ℕ) +
      ((0 : Fin (m + 1 + 1)) : ℕ)) • ∑ i, castForm (show (((0 : Fin (m + 1 + 1)).castSucc :
        Fin (m + 1 + 2)) : ℕ) + (m + 1 - ((0 : Fin (m + 1 + 1)) : ℕ)) = m + 1 by simp)
        (externalWedge (α (0 : Fin (m + 1 + 1)).castSucc i).1.1 (b 0 i).1) = 0 :=
    smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => by
      rw [show α (0 : Fin (m + 1 + 1)).castSucc i = 0 from h₀ i]
      exact (congrArg (castForm _) (externalWedge_zero_left _)).trans (castForm_zero _))
  have hz₁ : (-1 : ℝ) ^ (m + 1 + (m + 1 + 1) * ((Fin.last (m + 1)).succ : ℕ)) •
      ∑ i, castForm (show ((Fin.last (m + 1) : Fin (m + 1 + 1)) : ℕ) +
        (m + 1 + 1 - ((Fin.last (m + 1)).succ : ℕ)) = m + 1 by simp)
        (externalWedge (a (Fin.last (m + 1)) i).1 (β (Fin.last (m + 1)).succ i).1.1) = 0 :=
    smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => by
      rw [show β (Fin.last (m + 1)).succ i = 0 from h₁ i]
      exact (congrArg (castForm _) (externalWedge_zero_right _)).trans (castForm_zero _))
  refine (congrArg₂ (· - ·) (add_eq_right.2 hz₀) (add_eq_left.2 hz₁)).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine (Finset.sum_sub_distrib (ι := Fin (r k.castSucc.succ)) _ _).symm.trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact sub_eq_extDeriv_externalWedge (a k.castSucc i) (b k.succ i) _ _
    (by
      simp only [← pow_add, Fin.val_succ, Fin.val_castSucc]
      rw [
        show m + 1 + (m + 1 + 1) * ((k : ℕ) + 1) + ((k : ℕ) + 1) + (k : ℕ) =
          m + 1 + (m + 1 + 1) * ((k : ℕ) + 1) + 1 + 2 * (k : ℕ) by ring]
      simp [pow_add, pow_mul])
    (ha k.castSucc i) _ (hb k.succ i) _ _

end FieldTheoryResults.BV
