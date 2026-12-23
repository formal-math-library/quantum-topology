/-
The classes on pairs of the degree of the propagators.
-/
import Canon.Lemmas.FieldTheoryResults.BV.CrossPrimitive

/-!
# Classes on pairs in the degree of the propagators

A smooth closed form of the degree of the propagators with the conditions on pairs differs by a
derivative from the first sum of closed forms, against representatives of dual bases: its periods
are bilinear in classes, and are expanded in the bases.

## Main results

* `FieldTheoryResults.BV.exists_periodPairing`: the periods on classes.
* `FieldTheoryResults.BV.exists_firstPrimitive_add_extDeriv`: the decomposition.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The conditions on pairs form an external pair. -/
theorem isExternalPair_parts (P : PolarisedManifold n) :
    IsExternalPair P.orientation P.orientation
      (tangentialZero (P.incl '' P.aPart)) (tangentialZero (P.incl '' P.bPart))
      (tangentialZero (P.incl '' P.bPart)) (tangentialZero (P.incl '' P.aPart))
      (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart))
      (productTangentialZero (P.incl '' P.bPart) (P.incl '' P.aPart)) := by
  obtain ⟨hA, hB, hd, hb⟩ :=
    isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 P.aPart P.isClopen_aPart
  exact isExternalPair_tangentialZero P.orientation P.orientation hA hB hd hb hB hA hd.symm
    (hb.trans (union_comm _ _))

variable {l : ℕ} {σ : P.PairForm l}
  (hσ : σ ∈ cocyclesOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart)) univ l)

include hσ in
/-- **The periods of a closed form are bilinear in classes.** -/
theorem exists_periodPairing {i j : ℕ} (hdim : l + (i + j) = n + 1 + (n + 1)) :
    ∃ Φ : P.cohomologyB i →ₗ[ℝ] P.cohomologyA j →ₗ[ℝ] ℝ, ∀ (θ : P.closedB i) (φ : P.closedA j),
      Φ (P.classB i θ) (P.classA j φ) =
        pairing (P.orientation.prod P.orientation) σ (externalWedge θ.1.1 φ.1.1) := by
  have h := isExternalPair_parts P
  have hd : l + (i + j) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; exact hdim
  have hd' := hd.trans finrank_prod_models.symm
  have hσ' : σ ∈ cocyclesOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart))
      ((univ : Set P.M) ×ˢ (univ : Set P.M)) l := by rwa [univ_prod_univ]
  have hθc : ∀ θ : P.closedB i,
      θ.1.1 ∈ compactCocyclesIn (tangentialZero (P.incl '' P.bPart)) univ i :=
    fun θ => mem_compactCocyclesIn_univ (P.closedB_mem_cocyclesOn θ)
  have hφc : ∀ φ : P.closedA j,
      φ.1.1 ∈ cocyclesOn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' P.aPart)) univ j :=
    fun φ => mem_cocyclesOn_of_mem_ker P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 _ φ
  have hc := fun (θ : P.closedB i) (φ : P.closedA j) =>
    h.mem_compactFormsIn (hθc θ).1 (hφc φ).1
  let F : P.closedB i →ₗ[ℝ] P.closedA j →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun θ φ => pairing (P.orientation.prod P.orientation) σ (externalWedge θ.1.1 φ.1.1))
    (fun θ θ' φ => by
      show pairing _ σ (externalWedge (θ.1.1 + θ'.1.1) φ.1.1) = _
      rw [externalWedge_add_left]
      exact pairing_add_right _ hd' (isOpen_univ.prod isOpen_univ) hσ'.1 (hc θ φ) (hc θ' φ))
    (fun c θ φ => by
      show pairing _ σ (externalWedge (c • θ.1.1) φ.1.1) = _
      rw [externalWedge_smul_left, pairing_smul_right _ hd'])
    (fun θ φ φ' => by
      show pairing _ σ (externalWedge θ.1.1 (φ.1.1 + φ'.1.1)) = _
      rw [externalWedge_add_right]
      exact pairing_add_right _ hd' (isOpen_univ.prod isOpen_univ) hσ'.1 (hc θ φ) (hc θ φ'))
    (fun c θ φ => by
      show pairing _ σ (externalWedge θ.1.1 (c • φ.1.1)) = _
      rw [externalWedge_smul_right, pairing_smul_right _ hd'])
  have hr : ∀ (θ : P.closedB i) (φ : P.closedA j),
      φ.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart j → F θ φ = 0 := by
    intro θ φ he
    refine h.pairing_coboundary hd isOpen_univ hσ' (hθc θ) ?_
    cases j with
    | zero => exact fun x _ => congrFun ((Submodule.mem_bot ℝ).1 he) x
    | succ m =>
      obtain ⟨⟨ν, hν⟩, hνd⟩ := he
      exact ⟨ν, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1 hν,
        fun x _ => congrFun hνd x⟩
  have hl : ∀ (θ : P.closedB i) (φ : P.closedA j),
      θ.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart i → F θ φ = 0 := by
    intro θ φ he
    cases i with
    | zero =>
      show pairing _ σ (externalWedge θ.1.1 φ.1.1) = 0
      rw [show θ.1.1 = 0 from (Submodule.mem_bot ℝ).1 he,
        ← zero_smul ℝ (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ),
        externalWedge_smul_left, pairing_smul_right _ hd', zero_smul]
    | succ m =>
      obtain ⟨⟨ν, hν⟩, hνd⟩ := he
      show pairing _ σ (externalWedge θ.1.1 φ.1.1) = 0
      rw [show θ.1.1 = Manifold.extDeriv (𝓡∂ (n + 1)) ν from hνd.symm]
      exact h.pairing_coboundary_left (i := m) hd isOpen_univ hσ'
        ⟨(mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1 hν,
          univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩ (hφc φ)
  exact PolarisedManifold.exists_descend (Submodule.mkQ_surjective _)
    (Submodule.mkQ_surjective _) F
    (fun θ he φ => hl θ φ ((Submodule.Quotient.mk_eq_zero _ (x := θ)).1 he))
    (fun φ he θ => hr θ φ ((Submodule.Quotient.mk_eq_zero _ (x := φ)).1 he))

variable {r : Fin (n + 2) → ℕ}

/-- The first sum of closed forms is closed. -/
theorem extDeriv_firstPrimitive_closed (γ : ∀ p : Fin (n + 1), Fin (r p.succ) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (firstPrimitive (fun p i => (γ p i).1) β) = 0 := by
  rw [firstPrimitive, extDeriv_signedSum
    (f := fun (p : Fin (n + 1)) (i : Fin (r p.succ)) =>
      castForm (show (p : ℕ) + (n + 1 - (p.succ : ℕ)) = n by simp; omega)
        (externalWedge (γ p i).1.1 (β p.succ i).1.1))
    _ fun p i => externalWedge_mem_pairForms _ (γ p i).1 (β p.succ i).1]
  refine Finset.sum_eq_zero fun p _ => smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  exact (castForm_smooth_closed _ (externalWedge_smooth_closed (γ p i) (β p.succ i)).1
    (externalWedge_smooth_closed (γ p i) (β p.succ i)).2).2

/-- The periods of a product with complementary degrees on one of the factors. -/
theorem pairing_castForm_product {p q N i j : ℕ} (h : p + q = N)
    (hN : N + (i + j) = n + 1 + (n + 1)) (α : P.closedA p) (β : P.closedB q)
    (θ : P.closedB i) (φ : P.closedA j) :
    pairing (P.orientation.prod P.orientation) (castForm h (externalWedge α.1.1 β.1.1))
        (externalWedge θ.1.1 φ.1.1) =
      if p + i = n + 1 then (-1 : ℝ) ^ (q * i + p * i) *
        (P.wedgeIntegral θ.1.1 α.1.1 * P.wedgeIntegral β.1.1 φ.1.1) else 0 := by
  subst h
  rw [show castForm rfl (externalWedge α.1.1 β.1.1) = externalWedge α.1.1 β.1.1 from rfl]
  split_ifs with hp
  · rw [pairing_externalWedge _ _ (by simp; omega) (by simp; omega)
      ((WedgeAlgebra.isSmoothForm_wedgeForms α.1.2.1 θ.1.2.1).continuousInCharts)
      ((WedgeAlgebra.isSmoothForm_wedgeForms β.1.2.1 φ.1.2.1).continuousInCharts)]
    have hsgn : pairing P.orientation α.1.1 θ.1.1 =
        (-1 : ℝ) ^ (p * i) * P.wedgeIntegral θ.1.1 α.1.1 := by
      rw [PolarisedManifold.wedgeIntegral, pairing, wedgeForms_comm,
        integral_smul_form _ _ _ (by simp; omega), integral_castForm]
    rw [hsgn, pow_add]
    show _ * (_ * pairing P.orientation β.1.1 φ.1.1) =
      _ * (_ * pairing P.orientation β.1.1 φ.1.1)
    ring
  · exact pairing_externalWedge_eq_zero _ _ (by simp; omega) (by simp; omega)

/-- The periods of the first sum of closed forms. -/
theorem pairing_firstPrimitive (γ : ∀ p : Fin (n + 1), Fin (r p.succ) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) {i j : ℕ}
    (hij : n + (i + j) = n + 1 + (n + 1)) (θ : P.closedB i) (φ : P.closedA j) :
    pairing (P.orientation.prod P.orientation) (firstPrimitive (fun p k => (γ p k).1) β)
        (externalWedge θ.1.1 φ.1.1) =
      ∑ p : Fin (n + 1), if (p : ℕ) + i = n + 1 then
        ∑ k, (-1 : ℝ) ^ (n + (n + 1) * (p.succ : ℕ)) *
          ((-1 : ℝ) ^ ((n + 1 - (p.succ : ℕ)) * i + (p : ℕ) * i) *
            (P.wedgeIntegral θ.1.1 (γ p k).1.1 * P.wedgeIntegral (β p.succ k).1.1 φ.1.1))
      else 0 := by
  have hdim : n + (i + j) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hW := (isExternalPair_parts P).mem_compactFormsIn
    (mem_compactCocyclesIn_univ (P.closedB_mem_cocyclesOn θ)).1
    (mem_cocyclesOn_of_mem_ker P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 _ φ).1
  have hT : ∀ (p : Fin (n + 1)) (k : Fin (r p.succ)),
      castForm (show (p : ℕ) + (n + 1 - (p.succ : ℕ)) = n by simp; omega)
        (externalWedge (γ p k).1.1 (β p.succ k).1.1) ∈ cocyclesOn
          (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart))
          ((univ : Set P.M) ×ˢ (univ : Set P.M)) n := fun p k => by
    rw [univ_prod_univ]
    exact ⟨externalWedge_mem_pairForms _ (γ p k).1 (β p.succ k).1, fun z _ => congrFun
      (castForm_smooth_closed _ (externalWedge_smooth_closed (γ p k) (β p.succ k)).1
        (externalWedge_smooth_closed (γ p k) (β p.succ k)).2).2 z⟩
  rw [firstPrimitive, IsExternalPair.pairing_sum_left hdim isOpen_univ Finset.univ
    (fun p _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => hT p k)) hW]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pairing_smul_left _ (hdim.trans finrank_prod_models.symm), IsExternalPair.pairing_sum_left
    hdim isOpen_univ Finset.univ (fun k _ => hT p k) hW,
    Finset.smul_sum]
  simp only [pairing_castForm_product _ hij, smul_eq_mul]
  split_ifs
  · rfl
  · simp

/-- A pairing of classes expanded in dual bases. -/
theorem apply_eq_sum_sum {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p)))
    (hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    (a b : Fin (n + 2)) (Φ : P.cohomologyB (n + 1 - a) →ₗ[ℝ] P.cohomologyA b →ₗ[ℝ] ℝ)
    (θ : P.closedB (n + 1 - a)) (φ : P.closedA b) :
    Φ (P.classB _ θ) (P.classA _ φ) = ∑ k, ∑ s,
      P.wedgeIntegral θ.1.1 (repA _ (eA a s)).1.1 * Φ (eB a s) (eA b k) *
        P.wedgeIntegral (repB _ (eB b k)).1.1 φ.1.1 := by
  obtain ⟨D₁, hD₁⟩ := P.exists_cohomologyPairing (a : ℕ) (n + 1 - a)
  obtain ⟨D₂, hD₂⟩ := P.exists_cohomologyPairing (b : ℕ) (n + 1 - b)
  have hd₁ : ∀ k s, D₁.flip (eA a k) (eB a s) = if k = s then 1 else 0 := fun k s => by
    rw [LinearMap.flip_apply, ← hA _ (eA a k), ← hB _ (eB a s), hD₁, hdual]
    exact if_congr eq_comm rfl rfl
  have hd₂ : ∀ k s, D₂ (eB b k) (eA b s) = if k = s then 1 else 0 := fun k s => by
    rw [← hA _ (eA b s), ← hB _ (eB b k), hD₂, hdual]
  rw [PolarisedManifold.apply_eq_sum_of_biorthogonal (eA b) (fun k => D₂ (eB b k)) hd₂
    (Φ (P.classB _ θ)) (P.classA _ φ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e₂ : D₂ (eB b k) (P.classA b φ) = P.wedgeIntegral (repB _ (eB b k)).1.1 φ.1.1 :=
    (congrArg (fun y => D₂ y (P.classA b φ)) (hB _ (eB b k)).symm).trans (hD₂ _ φ)
  have e₁ := PolarisedManifold.apply_eq_sum_of_biorthogonal (eB a)
    (fun s => D₁.flip (eA a s)) hd₁ (Φ.flip (eA b k)) (P.classB (n + 1 - a) θ)
  have e₃ : ∀ s, D₁ (P.classB (n + 1 - a) θ) (eA a s) =
      P.wedgeIntegral θ.1.1 (repA _ (eA a s)).1.1 := fun s =>
    (congrArg (D₁ (P.classB (n + 1 - a) θ)) (hA _ (eA a s)).symm).trans (hD₁ θ _)
  simp only [LinearMap.flip_apply, e₃] at e₁
  rw [e₂]
  refine ((congrArg (· * _) e₁).trans (Finset.sum_mul _ _ _)).trans ?_
  exact Finset.sum_congr rfl fun s _ => congrArg (· * _) (mul_comm _ _)

/-- A weight of square one, distributed. -/
theorem weight_mul_sum {ι : Type*} [Fintype ι] {e : ℝ} (he : e * e = 1) (w : ℝ) (f g : ι → ℝ) :
    e * ((∑ s, e * f s * g s) * w) = ∑ s, g s * f s * w := by
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by linear_combination (f s * g s * w) * he

set_option maxHeartbeats 400000 in
/-- The periods of the combination with the coefficients of a pairing of classes. -/
theorem sum_wedgeIntegral_mul_eq {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p)))
    (hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    (a b : Fin (n + 2)) (Φ : P.cohomologyB (n + 1 - a) →ₗ[ℝ] P.cohomologyA b →ₗ[ℝ] ℝ)
    {e : ℝ} (he : e * e = 1) (θ : P.closedB (n + 1 - a)) (φ : P.closedA b) :
    ∑ k, e * (P.wedgeIntegral θ.1.1
        (∑ s, (e * Φ (eB a s) (eA b k)) • repA _ (eA a s)).1.1 *
      P.wedgeIntegral (repB _ (eB b k)).1.1 φ.1.1) = Φ (P.classB _ θ) (P.classA _ φ) := by
  obtain ⟨D, hD⟩ := P.exists_cohomologyPairing (a : ℕ) (n + 1 - a)
  have hlin : ∀ k, P.wedgeIntegral θ.1.1
      (∑ s, (e * Φ (eB a s) (eA b k)) • repA _ (eA a s)).1.1 =
      ∑ s, e * Φ (eB a s) (eA b k) * P.wedgeIntegral θ.1.1 (repA _ (eA a s)).1.1 := fun k => by
    rw [← hD θ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, map_smul, smul_eq_mul, hD θ]
  rw [apply_eq_sum_sum hA hB eA eB hdual a b Φ θ φ]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (congrArg (fun x => e * (x * _)) (hlin k)).trans
    (weight_mul_sum he _ (fun s => Φ (eB a s) (eA b k))
      fun s => P.wedgeIntegral θ.1.1 (repA _ (eA a s)).1.1)

/-- **The sum with the coefficients of a pairing of classes has this pairing as periods.** -/
theorem pairing_firstPrimitive_eq {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    (eA : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (n + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (n + 1 - p)))
    (hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    {c : Fin (n + 1) → ℝ}
    (hc : ∀ p, c p = (-1 : ℝ) ^ (n + (n + 1) * (p.succ : ℕ)) *
      (-1 : ℝ) ^ ((n + 1 - (p.succ : ℕ)) * (n + 1 - (p.castSucc : ℕ)) +
        (p : ℕ) * (n + 1 - (p.castSucc : ℕ))))
    (Φ : ∀ p : Fin (n + 1),
      P.cohomologyB (n + 1 - (p.castSucc : ℕ)) →ₗ[ℝ] P.cohomologyA (p.succ : ℕ) →ₗ[ℝ] ℝ)
    {i j : ℕ} (hij : n + (i + j) = n + 1 + (n + 1)) (θ : P.closedB i) (φ : P.closedA j) {x : ℝ}
    (h0 : ¬(1 ≤ j ∧ j ≤ n + 1) → x = 0)
    (h1 : ∀ p : Fin (n + 1), ∀ (hi : i = n + 1 - (p.castSucc : ℕ)) (hj : j = (p.succ : ℕ)),
      x = Φ p (P.classB _ (hi ▸ θ)) (P.classA _ (hj ▸ φ))) :
    pairing (P.orientation.prod P.orientation)
        (firstPrimitive (fun p k =>
          (∑ s, (c p * Φ p (eB p.castSucc s) (eA p.succ k)) • repA _ (eA p.castSucc s)).1)
          fun p k => repB _ (eB p k))
        (externalWedge θ.1.1 φ.1.1) = x := by
  refine (pairing_firstPrimitive
    (fun p k => ∑ s, (c p * Φ p (eB p.castSucc s) (eA p.succ k)) • repA _ (eA p.castSucc s))
    (fun p k => repB _ (eB p k)) hij θ φ).trans ?_
  by_cases hj : 1 ≤ j ∧ j ≤ n + 1
  swap
  · exact (Finset.sum_eq_zero fun p _ => if_neg (by omega)).trans (h0 hj).symm
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin (n + 1), (p₀.succ : ℕ) = j :=
    ⟨⟨j - 1, by omega⟩, by simp; omega⟩
  obtain rfl : j = (p₀.succ : ℕ) := hp₀.symm
  obtain rfl : i = n + 1 - (p₀.castSucc : ℕ) := by
    simp only [Fin.val_succ, Fin.val_castSucc] at hij ⊢; omega
  have he : c p₀ * c p₀ = 1 := by
    rw [hc, ← pow_add, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine (Finset.sum_eq_single p₀
    (fun p _ hp => if_neg fun h => hp (Fin.ext (by simp at h; omega)))
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  refine (if_pos (by simp)).trans ?_
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    ((sum_wedgeIntegral_mul_eq hA hB eA eB hdual p₀.castSucc p₀.succ (Φ p₀) he θ φ).trans
      (h1 p₀ rfl rfl).symm)
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (hc p₀).symm)

/-- **Every class is that of such a sum.** -/
theorem exists_firstPrimitive_add_extDeriv {m : ℕ} {P : PolarisedManifold (m + 1)}
    {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p}
    {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    {r : Fin (m + 1 + 2) → ℕ}
    (eA : ∀ p : Fin (m + 1 + 2), Basis (Fin (r p)) ℝ (P.cohomologyA p))
    (eB : ∀ p : Fin (m + 1 + 2), Basis (Fin (r p)) ℝ (P.cohomologyB (m + 1 + 1 - p)))
    (hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0)
    {σ : P.PairForm (m + 1)} (hσ : σ ∈ pairForms P (m + 1))
    (hσd : Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) σ = 0) :
    ∃ γ : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → P.closedA p, ∃ ν ∈ pairForms P m,
      σ = firstPrimitive (fun p i => (γ p i).1) (fun p i => repB _ (eB p i)) +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν := by
  have hσc : σ ∈ cocyclesOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart)) univ
      (m + 1) := ⟨hσ, fun z _ => congrFun hσd z⟩
  choose Φ hΦ using fun p : Fin (m + 1 + 1) =>
    exists_periodPairing hσc (i := m + 1 + 1 - (p.castSucc : ℕ)) (j := (p.succ : ℕ))
      (by simp; omega)
  let c : Fin (m + 1 + 1) → ℝ := fun p =>
    (-1 : ℝ) ^ (m + 1 + (m + 1 + 1) * (p.succ : ℕ)) *
      (-1 : ℝ) ^ ((m + 1 + 1 - (p.succ : ℕ)) * (m + 1 + 1 - (p.castSucc : ℕ)) +
        (p : ℕ) * (m + 1 + 1 - (p.castSucc : ℕ)))
  let γ : ∀ p : Fin (m + 1 + 1), Fin (r p.succ) → P.closedA p := fun p i =>
    ∑ s, (c p * Φ p (eB p.castSucc s) (eA p.succ i)) • repA _ (eA p.castSucc s)
  let B : ∀ p : Fin (m + 1 + 2), Fin (r p) → P.closedB (m + 1 + 1 - p) := fun p i =>
    repB _ (eB p i)
  have hL : firstPrimitive (fun p i => (γ p i).1) B ∈
      cocyclesOn (productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart)) univ (m + 1) :=
    ⟨firstPrimitive_mem _ B, fun z _ => congrFun (extDeriv_firstPrimitive_closed γ B) z⟩
  obtain ⟨hcA, hcB, hd, hb⟩ :=
    isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 P.aPart P.isClopen_aPart
  obtain ⟨ν, hν, hνd⟩ := mem_coboundariesOn_productTangentialZero_of_periods_eq_zero
    P.orientation P.orientation hcA hcB hd hb hcB hcA hd.symm (hb.trans (union_comm _ _))
    (Submodule.sub_mem _ hσc hL) fun i j hij θ hθ φ hφ => by
      obtain ⟨θ', rfl⟩ : ∃ θ' : P.closedB i, θ'.1.1 = θ :=
        ⟨⟨⟨θ, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).2
          hθ.1⟩, LinearMap.mem_ker.2 (funext fun x => hθ.2 x (mem_univ x))⟩, rfl⟩
      obtain ⟨φ', rfl⟩ : ∃ φ' : P.closedA j, φ'.1.1 = φ :=
        ⟨⟨⟨φ, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).2
          hφ.1⟩, LinearMap.mem_ker.2 (funext fun x => hφ.2 x (mem_univ x))⟩, rfl⟩
      obtain ⟨Ψ, hΨ⟩ := exists_periodPairing hσc hij
      have hdim : m + 1 + (i + j) = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1)) ×
          EuclideanSpace ℝ (Fin (m + 1 + 1))) := by
        rw [finrank_prod, finrank_euclideanSpace_fin]; omega
      have hW := (isExternalPair_parts P).mem_compactFormsIn
        (mem_compactCocyclesIn_univ (P.closedB_mem_cocyclesOn θ')).1
        (mem_cocyclesOn_of_mem_ker P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 _ φ').1
      rw [pairing_sub_left _ hdim (isOpen_univ.prod isOpen_univ)
        (by rw [univ_prod_univ]; exact hσ) (by rw [univ_prod_univ]; exact hL.1) hW,
        sub_eq_zero, ← hΨ]
      refine (pairing_firstPrimitive_eq hA hB eA eB hdual (c := c) (fun _ => rfl) Φ hij θ' φ'
        (fun hj => ?_) fun p hi hj => ?_).symm
      · rcases not_and_or.1 hj with h | h
        · have h0 : P.classB i θ' = 0 := P.cohomologyB_eq_zero (by omega) _
          exact (congrArg (fun y => Ψ y (P.classA j φ')) h0).trans (LinearMap.map_zero₂ Ψ _)
        · have h0 : P.classA j φ' = 0 := P.cohomologyA_eq_zero (by omega) _
          exact (congrArg (Ψ (P.classB i θ')) h0).trans (LinearMap.map_zero _)
      · subst hi hj
        exact (hΨ θ' φ').trans (hΦ p θ' φ').symm
  exact ⟨γ, ν, hν, sub_eq_iff_eq_add'.1 (funext fun z => (hνd z (mem_univ z)).symm)⟩

end FieldTheoryResults.BV
