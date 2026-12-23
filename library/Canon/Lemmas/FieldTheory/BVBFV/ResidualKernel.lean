/-
The kernel of the projection onto the residual fields, and its periods.
-/
import Canon.FieldTheory.BVBFV.GradedWedge
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Manifold.LocalCohomology.RelativeProductPeriods
import Canon.Lemmas.Manifold.WedgeAlgebra.ProductIntegral

/-!
# The kernel of the residual fields

For closed forms `α p i`, vanishing on `∂₁M`, and `β p i`, vanishing on `∂₂M`, the form
`crossForm α β` is `∑ p, (-1) ^ (n + (n + 1) p) ∑ i, π₁*(α p i) ∧ π₂*(β p i)` on `M × M`.

## Main definitions and results

* `BVBFV.crossForm`: the form.
* `BVBFV.crossForm_eq_sum_wedgeValue`: its values as graded products.
* `BVBFV.crossForm_smooth_closed`: it is smooth and closed.
* `BVBFV.PolarisedManifold.pairing_crossForm_eq_sum`: its integral against external products.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A form on pairs of points which is smooth in every chart at the pairs of distinct points is
smooth at such a pair in the chart at the pair. -/
theorem contDiffWithinAt_of_forall_contDiffOn {q : ℕ}
    {η : (x : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ x₀ : P.M × P.M,
      ContDiffOn ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀ η)
        ((extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).target ∩
          (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x₀).symm ⁻¹' {x | x.1 ≠ x.2}))
    (z : P.M × P.M) (hz : z.1 ≠ z.2) :
    ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z z) := by
  set e := extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z
  have hm : e z ∈ e.target ∩ e.symm ⁻¹' {x | x.1 ≠ x.2} :=
    ⟨mem_extChartAt_target z, by rwa [mem_preimage, e.left_inv (mem_extChartAt_source z)]⟩
  refine (h z _ hm).mono_of_mem_nhdsWithin (inter_mem (extChartAt_target_mem_nhdsWithin z) ?_)
  have hc : ContinuousWithinAt e.symm (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) (e z) :=
    (continuousOn_extChartAt_symm z _ (mem_extChartAt_target z)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)
  exact hc.preimage_mem_nhdsWithin
    ((isClosed_diagonal.isOpen_compl).mem_nhds
      (by rwa [e.left_inv (mem_extChartAt_source z), mem_compl_iff, mem_diagonal_iff]))

/-- The product of two forms, as a value of the graded product of a list. -/
theorem wedgeValue_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p q N : ℕ}
    (a : V [⋀^Fin p]→L[ℝ] ℝ) (b : V [⋀^Fin q]→L[ℝ] ℝ) (h : p + q = N) (w : Fin N → V) :
    wedgeValue [⟨p, a⟩, ⟨q, b⟩] w = wedgeAt a b (w ∘ Fin.cast h) := by
  subst h
  rw [wedgeValue, dif_pos (show degreeSum [(⟨p, a⟩ : HomForm V), ⟨q, b⟩] = p + q from rfl)]
  have hone : wedgeAt b (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ)) = b := by
    ext v
    rw [WedgeAlgebra.wedgeAt_apply]
    have h1 : (fun u : Fin (q + 0) → V => b (u ∘ Fin.castAdd 0) *
        ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ) (u ∘ Fin.natAdd q)) = b := by
      funext u
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply, mul_one]
      rfl
    rw [h1, WedgeAlgebra.altSum_map]
    simp [Nat.factorial_ne_zero]
  show wedgeAt a (wedgeAt b (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (1 : ℝ))) _ = _
  rw [hone]
  rfl

/-- The kernel built from closed forms in complementary degrees, with the signs of the derivative
of a propagator. -/
def crossForm {r : Fin (n + 2) → ℕ} (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) : (x : P.M × P.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ∑ p : Fin (n + 2), (-1 : ℝ) ^ (n + (n + 1) * (p : ℕ)) •
    ∑ i, castForm (show (p : ℕ) + (n + 1 - p) = n + 1 by omega)
      (externalWedge (α p i).1.1 (β p i).1.1)

/-- The value of an external product as a graded product of a list. -/
theorem wedgeValue_eq_externalWedge {p q N : ℕ} (h : p + q = N)
    (a : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (b : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (x : P.M × P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue
        [⟨p, ContinuousAlternatingMap.compContinuousLinearMap (a x.1)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace ℝ (Fin (n + 1))))⟩,
          ⟨q, ContinuousAlternatingMap.compContinuousLinearMap (b x.2)
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1)))
              (EuclideanSpace ℝ (Fin (n + 1))))⟩] w =
      castForm h (externalWedge a b) x w := by
  subst h
  refine ((wedgeValue_pair _ _ rfl _).trans ?_).trans (castForm_apply _ _ _ _).symm
  show _ = wedgeForms (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.fst a)
    (pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (𝓡∂ (n + 1)) Prod.snd b) x _
  simp only [wedgeForms, pullback, mfderiv_fst, mfderiv_snd]
  rfl

variable {r : Fin (n + 2) → ℕ} (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
  (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p))

/-- The kernel at a pair of points as a sum of graded products. -/
theorem crossForm_eq_sum_wedgeValue (x : P.M × P.M)
    (w : Fin (n + 1) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    crossForm α β x w = ∑ p : Fin (n + 2), (-1) ^ (n + (n + 1) * (p : ℕ)) * ∑ i, wedgeValue
      [⟨p, ContinuousAlternatingMap.compContinuousLinearMap ((α p i).1.1 x.1)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace ℝ (Fin (n + 1))))⟩,
        ⟨n + 1 - p, ContinuousAlternatingMap.compContinuousLinearMap ((β p i).1.1 x.2)
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1)))
            (EuclideanSpace ℝ (Fin (n + 1))))⟩] w := by
  simp only [crossForm, Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  exact (wedgeValue_eq_externalWedge (show (p : ℕ) + (n + 1 - p) = n + 1 by omega) _ _ x w).symm

/-- Renaming the degree of a smooth closed form. -/
theorem castForm_smooth_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {p q : ℕ} (h : p = q)
    {η : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (hη : IsSmoothForm I η) (hd : extDeriv I η = 0) :
    IsSmoothForm I (castForm h η) ∧ extDeriv I (castForm h η) = 0 := by
  subst h
  exact ⟨hη, hd⟩

/-- The external product of two of the closed forms is smooth and closed. -/
theorem externalWedge_smooth_closed {p q : ℕ} (a : P.closedA p) (b : P.closedB q) :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (externalWedge a.1.1 b.1.1) ∧
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (externalWedge a.1.1 b.1.1) = 0 := by
  refine ⟨isSmoothForm_externalWedge a.1.2.1 b.1.2.1, ?_⟩
  have hd : extDeriv (𝓡∂ (n + 1)) a.1.1 = 0 := LinearMap.mem_ker.1 a.2
  have hd' : extDeriv (𝓡∂ (n + 1)) b.1.1 = 0 := LinearMap.mem_ker.1 b.2
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_externalWedge a.1.2.1 b.1.2.1, hd, hd', externalWedge_zero_left]
  show castForm _ (0 : (z : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z
      [⋀^Fin (p + 1 + q)]→L[ℝ] ℝ) z v +
    (-1 : ℝ) ^ p • externalWedge a.1.1 (0 : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y
      [⋀^Fin (q + 1)]→L[ℝ] ℝ) z v = 0
  rw [castForm_apply, ← zero_smul ℝ (0 : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y
    [⋀^Fin (q + 1)]→L[ℝ] ℝ), externalWedge_smul_right]
  simp

/-- The kernel is smooth and closed. -/
theorem crossForm_smooth_closed :
    IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (crossForm α β) ∧
      extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (crossForm α β) = 0 := by
  set L := extDerivLinear ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)
  have hterm := fun (p : Fin (n + 2)) (i : Fin (r p)) => castForm_smooth_closed
    (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (X := P.M × P.M)
    (show (p : ℕ) + (n + 1 - p) = n + 1 by omega)
    (externalWedge_smooth_closed (α p i) (β p i)).1 (externalWedge_smooth_closed (α p i) (β p i)).2
  let S : Fin (n + 2) → smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1) :=
    fun p => (-1 : ℝ) ^ (n + (n + 1) * (p : ℕ)) • ∑ i, ⟨_, (hterm p i).1⟩
  have hsum : crossForm α β = (∑ p, S p).1 := by
    simp [crossForm, S]
  rw [hsum]
  refine ⟨(∑ p, S p).2, ?_⟩
  show L (∑ p, S p) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
  exact fun i _ => (hterm p i).2

namespace PolarisedManifold

variable (P)

/-- An external product of two closed forms with conditions on `M` pairs with the product of two
forms of complementary degrees to the product of the two integrals, up to a sign. -/
theorem pairing_castForm_externalWedge {p q i j : ℕ} (hpq : p + q = n + 1)
    (hij : i + j = n + 1) (α : P.closedA p) (β : P.closedB q)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ)
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ) :
    pairing (P.orientation.prod P.orientation) (castForm hpq (externalWedge α.1.1 β.1.1))
        (externalWedge θ φ) =
      if p = j then (-1 : ℝ) ^ (i * (n + 1)) *
        (P.wedgeIntegral θ α.1.1 * P.wedgeIntegral β.1.1 φ) else 0 := by
  rw [show pairing (P.orientation.prod P.orientation) (castForm hpq (externalWedge α.1.1 β.1.1))
      (externalWedge θ φ) = pairing (P.orientation.prod P.orientation)
        (externalWedge α.1.1 β.1.1) (externalWedge θ φ) by
    rw [pairing, wedgeForms_castForm_left, integral_castForm]; rfl]
  split_ifs with hp
  · rw [pairing_externalWedge _ _ (by simp; omega) (by simp; omega)
      ((WedgeAlgebra.isSmoothForm_wedgeForms α.1.2.1 hθ).continuousInCharts)
      ((WedgeAlgebra.isSmoothForm_wedgeForms β.1.2.1 hφ).continuousInCharts)]
    have hsgn : pairing P.orientation α.1.1 θ =
        (-1 : ℝ) ^ (p * i) * P.wedgeIntegral θ α.1.1 := by
      rw [wedgeIntegral, pairing, wedgeForms_comm, integral_smul_form _ _ _ (by simp; omega),
        integral_castForm]
    rw [hsgn, show i * (n + 1) = q * i + p * i by rw [← hpq]; ring, pow_add]
    show _ * (_ * pairing P.orientation β.1.1 φ) = _ * (_ * pairing P.orientation β.1.1 φ)
    ring
  · exact pairing_externalWedge_eq_zero _ _ (by simp; omega) (by simp; omega)

/-- The pairing of a kernel with an external product of two forms of complementary degrees. -/
theorem pairing_crossForm_eq_sum (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) {i j : ℕ} (hij : i + j = n + 1)
    {θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡∂ (n + 1)) θ)
    {φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : IsSmoothForm (𝓡∂ (n + 1)) φ) (p₀ : Fin (n + 2)) (hp₀ : (p₀ : ℕ) = j) :
    pairing (P.orientation.prod P.orientation) (crossForm α β) (externalWedge θ φ) =
      -∑ k, P.wedgeIntegral θ (α p₀ k).1.1 * P.wedgeIntegral (β p₀ k).1.1 φ := by
  have hdim : n + 1 + (i + j) = finrank ℝ
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin]; omega
  have hdim' := hdim.trans finrank_prod_models
  have hT : ∀ p k, castForm (show ((p : Fin (n + 2)) : ℕ) + (n + 1 - p) = n + 1 by omega)
      (externalWedge (α p k).1.1 (β p k).1.1) ∈ cocyclesOn
        (unrestricted (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M := P.M × P.M))
        ((univ : Set P.M) ×ˢ (univ : Set P.M)) (n + 1) := fun p k => by
    obtain ⟨hs, hd⟩ := castForm_smooth_closed
      (show ((p : Fin (n + 2)) : ℕ) + (n + 1 - p) = n + 1 by omega)
      (externalWedge_smooth_closed (α p k) (β p k)).1
      (externalWedge_smooth_closed (α p k) (β p k)).2
    exact ⟨fun z _ => ⟨hs.contDiffWithinAt z, trivial⟩, fun z _ => congrFun hd z⟩
  have hW : externalWedge θ φ ∈ compactFormsIn
      (unrestricted (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M := P.M × P.M))
      ((univ : Set P.M) ×ˢ (univ : Set P.M)) (i + j) :=
    ⟨fun z _ => ⟨(isSmoothForm_externalWedge hθ hφ).contDiffWithinAt z, trivial⟩, univ,
      isCompact_univ, fun z _ => ⟨trivial, trivial⟩, fun z hz => absurd (mem_univ z) hz⟩
  rw [crossForm, IsExternalPair.pairing_sum_left hdim' isOpen_univ Finset.univ
    (fun p _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => hT p k)) hW]
  rw [Finset.sum_eq_single p₀ (fun p _ hp => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [pairing_smul_left _ hdim, IsExternalPair.pairing_sum_left hdim' isOpen_univ Finset.univ
      (fun k _ => hT p₀ k) hW]
    simp only [P.pairing_castForm_externalWedge _ hij _ _ hθ hφ, hp₀, if_true]
    rw [← Finset.mul_sum, smul_eq_mul, ← mul_assoc, ← pow_add]
    have hsign : (-1 : ℝ) ^ (n + (n + 1) * j + i * (n + 1)) = -1 := by
      rw [mul_comm i, add_assoc, ← mul_add, Nat.add_comm j i, hij]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact Odd.neg_one_pow ⟨2 * m * m + 3 * m, by ring⟩
      · exact Odd.neg_one_pow ⟨2 * (m + 1) * (m + 1) + m, by ring⟩
    rw [hsign, neg_one_mul]
  · rw [pairing_smul_left _ hdim, IsExternalPair.pairing_sum_left hdim' isOpen_univ Finset.univ
      (fun k _ => hT p k) hW, Finset.sum_eq_zero fun k _ => by
        rw [P.pairing_castForm_externalWedge _ hij _ _ hθ hφ,
          if_neg fun h => hp (Fin.ext (h.trans hp₀.symm))], smul_zero]

end PolarisedManifold

end BVBFV
