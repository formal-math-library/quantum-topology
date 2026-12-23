/-
The gauge fixing with the two representations exchanged.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosedKernel
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.WedgeIntegralLinear
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# The opposite gauge fixing

If `η` is a propagator of abelian BF theory on a polarised manifold of dimension `d`, then
`(-1) ^ d T*η`, where `T` exchanges the two points, is a propagator for the opposite boundary
conditions and the exchanged representatives.

## Main definitions

* `BVBFV.PolarisedManifold.opposite`: the manifold with the two representations exchanged.
* `BVBFV.GaugeFixing.opposite`: the opposite gauge fixing.
-/

open Filter Set Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The manifold with the two representations exchanged. -/
abbrev PolarisedManifold.opposite (P : PolarisedManifold n) : PolarisedManifold n :=
  { P with aPart := P.bPart, isClopen_aPart := P.isClopen_aPart.compl }

/-- The part `∂_A` is the part `∂_B` for the exchanged representations. -/
theorem PolarisedManifold.aPart_eq_opposite_bPart (P : PolarisedManifold n) :
    (⟨P.aPart, P.isClopen_aPart.isOpen⟩ : TopologicalSpace.Opens P.N) =
      ⟨P.opposite.bPart, P.opposite.isClopen_aPart.compl.isOpen⟩ :=
  TopologicalSpace.Opens.ext (compl_compl P.aPart).symm

/-- The product of two forms in the other order. -/
theorem crossValue_comm {p q N : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b w = (-1) ^ (p * q) * crossValue b a fun i => (w i).swap := by
  set F := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (EuclideanSpace ℝ (Fin (n + 1)))
  set S := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (EuclideanSpace ℝ (Fin (n + 1)))
  have h := wedgeValue_map_comp [⟨q, b.compContinuousLinearMap F⟩, ⟨p, a.compContinuousLinearMap S⟩]
    (S.prod F) w
  exact (wedgeValue_swap _ _ [] w).trans (congrArg (_ * ·) h)

/-- The product of two forms in the other order, with the sign put to the second form. -/
theorem crossValue_smul_comm {p q N : ℕ} (h : p + q = N)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a ((-1 : ℝ) ^ (p * q) • b) w = crossValue b a fun i => (w i).swap := by
  have h1 : crossValue a ((-1 : ℝ) ^ (p * q) • b) w = (-1 : ℝ) ^ (p * q) * crossValue a b w := by
    have h2 : ((-1 : ℝ) ^ (p * q) • b).compContinuousLinearMap (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))) =
      (-1 : ℝ) ^ (p * q) • b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _) := rfl
    rw [crossValue, crossValue, wedgeValue_pair _ _ h, wedgeValue_pair _ _ h, h2,
      WedgeAlgebra.wedgeAt_smul_right]
    rfl
  rw [h1, crossValue_comm, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

section Parts

variable {s t : TopologicalSpace.Opens P.N} (h : s = t)

/-- The cohomologies relative to equal parts of the boundary. -/
def classOfEq (q : ℕ) : P.dirichletCohomology s q ≃ₗ[ℝ]
    P.dirichletCohomology t q :=
  h ▸ LinearEquiv.refl ℝ _

variable (ρ : ∀ q, P.dirichletCohomology s q →ₗ[ℝ]
  LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q))

/-- Representatives relative to a part of the boundary as such relative to an equal part. -/
def repOfEq : ∀ q, P.dirichletCohomology t q →ₗ[ℝ]
    LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q) :=
  h ▸ ρ

theorem repOfEq_classOfEq (q : ℕ) (x) : (repOfEq h ρ q (classOfEq h q x)).1.1 = (ρ q x).1.1 := by
  subst h
  rfl

theorem relativeClass_repOfEq
    (hρ : ∀ q x, P.dirichletClass s q (ρ q x) = x) (q : ℕ) (x) :
    P.dirichletClass t q (repOfEq h ρ q x) = x := by
  subst h
  exact hρ q x

end Parts

variable {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
  {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}

/-- Dual bases for the exchanged representations, with the same kernel. -/
theorem exists_oppositeBases {a b p q r : ℕ} (ha : a = q) (hb : b = p) (hpq : p + q = n + 1)
    (e : Basis (Fin r) ℝ (P.cohomologyA a)) (f : Basis (Fin r) ℝ (P.cohomologyB b))
    (hd : ∀ i j, P.wedgeIntegral (repB b (f i)).1.1 (repA a (e j)).1.1 = if i = j then 1 else 0) :
    ∃ (e' : Basis (Fin r) ℝ (P.cohomologyB p)) (f' : Basis (Fin r) ℝ (P.cohomologyA q)),
      (∀ i j, P.wedgeIntegral (repA q (f' i)).1.1 (repB p (e' j)).1.1 = if i = j then 1 else 0) ∧
      ∀ (x : P.M × P.M) (w : Fin (n + 1) →
          EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
        ∑ i, crossValue ((repB p (e' i)).1.1 x.1) ((repA q (f' i)).1.1 x.2) w =
          ∑ i, crossValue ((repA a (e i)).1.1 x.2) ((repB b (f i)).1.1 x.1)
            fun i => (w i).swap := by
  subst ha hb
  have hc : (-1 : ℝ) ^ (b * a) * (-1) ^ (b * a) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  let φ : P.cohomologyA a ≃ₗ[ℝ] P.cohomologyA a :=
    LinearEquiv.smulOfNeZero ℝ _ ((-1 : ℝ) ^ (b * a)) (by simp)
  have hrep : ∀ i, (repA a (e.map φ i)).1.1 = (-1 : ℝ) ^ (b * a) • (repA a (e i)).1.1 := fun i => by
    rw [Basis.map_apply, LinearEquiv.smulOfNeZero_apply, map_smul]
    rfl
  refine ⟨f, e.map φ, fun i j => ?_, fun x w => ?_⟩
  · rw [hrep]
    refine (integral_wedgeForms_smul_left P.orientation _ (repA a (e i)).1.1
      (repB b (f j)).1.1).trans ?_
    refine (congrArg (_ * ·) (P.wedgeIntegral_comm ((add_comm a b).trans hpq) _ _)).trans ?_
    rw [← mul_assoc, mul_comm a b, hc, one_mul, hd]
    exact if_congr eq_comm rfl rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrep]
    exact crossValue_smul_comm hpq _ _ w

/-- **The transpose of a propagator is a propagator for the opposite boundary conditions**, with
the sign `(-1) ^ d`. -/
theorem IsPropagator.opposite {η : P.PairForm n} (h : IsPropagator P repA repB η) :
    IsPropagator P.opposite repB (repOfEq P.aPart_eq_opposite_bPart repA)
      ((-1 : ℝ) ^ (n + 1) • transposeForm η) := by
  obtain ⟨hs, hA, hB, ⟨r, eA, eB, hd, hη⟩, ht⟩ := h
  have hsq : (-1 : ℝ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine ⟨isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2
    (isSmoothOnTwoPoints_transposeForm hs)).smul _), fun z hz y hy u w => ?_,
    fun z hz x hx u w => ?_, ?_, fun y hy => ?_⟩
  · refine mul_eq_zero_of_right ((-1 : ℝ) ^ (n + 1)) ?_
    exact (transposeForm_apply η (P.incl z, y) _).trans (hB z hz y hy.symm u w)
  · refine mul_eq_zero_of_right ((-1 : ℝ) ^ (n + 1)) ?_
    exact (transposeForm_apply η (x, P.incl z) _).trans (hA z (not_not.1 hz) x hx.symm u w)
  · choose e' f' hd' hk using fun p : Fin (n + 2) => exists_oppositeBases
      (repA := repA) (repB := repB) (p := p) (q := n + 1 - p) (Fin.val_rev p |>.trans (by omega))
      (by rw [Fin.val_rev]; omega) (by omega) (eA p.rev) (eB p.rev) (hd p.rev)
    refine ⟨fun p => r p.rev, e', fun p => (f' p).map (classOfEq P.aPart_eq_opposite_bPart _),
      fun p i j => ?_, fun x hx w => ?_⟩
    · exact (congrArg (fun α => P.wedgeIntegral α (repB p (e' p j)).1.1)
        (repOfEq_classOfEq _ repA _ (f' p i))).trans (hd' p i j)
    · have h1 : Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((-1 : ℝ) ^ (n + 1) • transposeForm η) x w = (-1 : ℝ) ^ (n + 1) *
            Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x.swap
              fun i => ((w i).2, (w i).1) := by
        rw [Manifold.extDeriv_smul]
        refine congrArg ((-1 : ℝ) ^ (n + 1) * ·) ?_
        rw [extDeriv_transposeForm (hs.contDiffWithinAt _ hx.symm)]
        exact transposeForm_apply _ x w
      have h2 := hη x.swap hx.symm fun i => ((w i).2, (w i).1)
      have h3 : ∀ p : Fin (n + 2), ∑ i, crossValue ((repB p (e' p i)).1.1 x.1)
          ((repOfEq P.aPart_eq_opposite_bPart repA (n + 1 - p)
            ((f' p).map (classOfEq P.aPart_eq_opposite_bPart _) i)).1.1 x.2) w =
          ∑ i, crossValue ((repA p.rev (eA p.rev i)).1.1 x.2)
            ((repB (n + 1 - p.rev) (eB p.rev i)).1.1 x.1) fun i => (w i).swap := fun p =>
        (Finset.sum_congr rfl fun i _ => congrArg (fun α => crossValue ((repB p (e' p i)).1.1 x.1)
          (α x.2) w) (repOfEq_classOfEq _ repA _ (f' p i))).trans (hk p x w)
      refine h1.trans ((congrArg _ h2).trans (Eq.trans ?_
        (Finset.sum_congr rfl fun p _ => congrArg _ (h3 p)).symm))
      rw [Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, ← pow_add]
      refine congrArg (· * _) (neg_one_pow_congr (Nat.even_add.1 ?_))
      have h4 : ((Fin.revPerm p : Fin (n + 2)) : ℕ) + p = n + 1 := by
        rw [Fin.revPerm_apply, Fin.val_rev]
        omega
      rw [show n + 1 + (n + (n + 1) * ((Fin.revPerm p : Fin (n + 2)) : ℕ)) + (n + (n + 1) * p) =
        2 * n + (n + 1) * (((Fin.revPerm p : Fin (n + 2)) : ℕ) + p + 1) by ring, h4]
      exact (even_two_mul n).add (Nat.even_mul_succ_self (n + 1))
  · have h2 := (tendsto_integral_spherePair_transposeForm hs hy (ht y hy)).const_mul
      ((-1 : ℝ) ^ (n + 1))
    rw [mul_one, hsq] at h2
    refine h2.congr fun r => ?_
    rw [← mul_assoc, mul_comm _ (chartSign P y), mul_assoc]
    refine congrArg (chartSign P y * ·) ?_
    refine (integral_smul_form (Manifold.sphereOrientation n) _ _
      finrank_euclideanSpace_fin.symm).symm.trans ?_
    rw [← pullback_smul]
    rfl

/-- The opposite gauge fixing: the representations are exchanged and the propagator transposed. -/
def GaugeFixing.opposite (G : GaugeFixing P) : GaugeFixing P.opposite where
  repA := G.repB
  classA_repA := G.classB_repB
  repB := repOfEq P.aPart_eq_opposite_bPart G.repA
  classB_repB := relativeClass_repOfEq _ _ G.classA_repA
  propagator := (-1 : ℝ) ^ (n + 1) • transposeForm G.propagator
  isPropagator := G.isPropagator.opposite

end BVBFV
