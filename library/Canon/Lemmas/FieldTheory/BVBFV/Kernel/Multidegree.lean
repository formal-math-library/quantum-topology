/-
One current for the products of forms of all degrees.
-/
import Canon.Lemmas.FieldTheory.BVBFV.DeRhamProduct
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Current
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.SmoothFormTopology.Pullback
import Mathlib.LinearAlgebra.Lagrange

/-!
# Forms on a power of a manifold by their degrees in the factors

On a power `X ^ m` of a manifold the multiplication of the tangent vectors of each factor by a
number acts on the forms.  The products `π₁*β₁ ∧ ⋯ ∧ πₘ*βₘ` of forms on the factors are
eigenvectors, and for suitable numbers the degrees of the factors can be read off from the
eigenvalue.  So functionals of the products of forms of given degrees, one for each list of degrees,
are given by one functional on the forms of all degrees.

## Main results

* `BVBFV.Kernel.exists_current_forall_degree`: the kernel theorem for forms of all degrees.
-/

open scoped ContDiff Topology Manifold
open Filter Set Manifold Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.Kernel

/-- A polynomial in an operator acts on an eigenvector by its value at the eigenvalue. -/
theorem aeval_apply_of_eq_smul {W : Type*} [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [IsTopologicalAddGroup W] [ContinuousConstSMul ℝ W] (T : W →L[ℝ] W) {x : W} {μ : ℝ}
    (h : T x = μ • x) (p : ℝ[X]) : aeval T p x = p.eval μ • x := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, eval_C]; rfl
  | add p q hp hq => rw [map_add, eval_add, add_smul, ← hp, ← hq]; rfl
  | monomial j a hj =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X, mul_smul, smul_comm, ← hj,
      ← map_smul, ← h]
    rfl

/-- The numbers `2 ^ (n + 1) ^ k` separate the degrees in the factors that are at most `n`. -/
theorem injective_prod_pow (n m : ℕ) :
    Function.Injective fun d : Fin m → Fin (n + 1) =>
      ∏ k : Fin m, ((2 : ℝ) ^ (n + 1) ^ (k : ℕ)) ^ (d k : ℕ) := by
  intro d d' h
  have h1 (d : Fin m → Fin (n + 1)) : ∏ k : Fin m, ((2 : ℝ) ^ (n + 1) ^ (k : ℕ)) ^ (d k : ℕ) =
      2 ^ (finFunctionFinEquiv d : ℕ) := by
    simp only [finFunctionFinEquiv_apply, ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm]
  simp only [h1] at h
  exact finFunctionFinEquiv.injective
    (Fin.ext (pow_right_injective₀ two_pos (OfNat.ofNat_ne_one 2) h))

variable {n m : ℕ}

/-- The multiplication of the vectors of each factor by a number. -/
def scaleVector (n : ℕ) (c : Fin m → ℝ) :
    (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin n) :=
  .pi fun k => c k • .proj k

/-- Products of forms on the factors are eigenvectors. -/
theorem blockWedge_comp_scaleVector {d : Fin m → ℕ} (c : Fin m → ℝ)
    (α : ∀ k, EuclideanSpace ℝ (Fin n) [⋀^Fin (d k)]→L[ℝ] ℝ) :
    (blockWedge α).compContinuousLinearMap (scaleVector n c) =
      (∏ k, c k ^ d k) • blockWedge α := by
  rw [blockWedge_comp α (scaleVector n c) (fun k => c k • .id ℝ _) fun _ _ => rfl]
  have h (k : Fin m) : (α k).compContinuousLinearMap (c k • .id ℝ _) = c k ^ d k • α k := by
    ext v
    have h := (α k).map_smul_univ (fun _ => c k) v
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  simp only [h]
  exact (blockWedgeMultilinear (EuclideanSpace ℝ (Fin n)) d).map_smul_univ (fun k => c k ^ d k) α

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] {q : ℕ}

/-- The smooth forms of degree `q` on a power of a manifold. -/
abbrev PowerForms (n m : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X] (q : ℕ) : Type :=
  FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) q

/-- A form on a power, its arguments multiplied factor by factor, read in a product of charts. -/
theorem formInChartB_scale (c : Fin m → ℝ)
    (η : (y : Fin m → X) →
      TangentSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    {e : Fin m → X} {u : Fin m → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (extChartAt (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) e).target) :
    formInChartB (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) e
        (fun y => (η y).compContinuousLinearMap (scaleVector n c)) u =
      (formInChartB (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) e η u).compContinuousLinearMap
        (scaleVector n c) := by
  rw [extChartAt_pi_target] at hu
  have h := tangentCoordChange_pi e _ fun k => (extChartAt (𝓡 n) (e k)).map_target (hu k)
  refine ContinuousAlternatingMap.ext fun v => congrArg (η _) (funext fun i => funext fun k => ?_)
  refine (congrArg (c k • ·) (h (v i) k)).trans (Eq.trans ?_ (h (scaleVector n c (v i)) k).symm)
  exact (map_smul _ (c k) (v i k)).symm

/-- The multiplication of the vectors of each factor by a number, on alternating forms. -/
def scaleForm (n : ℕ) (c : Fin m → ℝ) (q : ℕ) :
    ((Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ]
      (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (scaleVector n c)

/-- The operator on the forms of a power that multiplies the vectors of each factor by a number. -/
def scaleLinear (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] (c : Fin m → ℝ) (q : ℕ) :
    PowerForms n m X q →ₗ[ℝ] PowerForms n m X q where
  toFun η := ⟨fun y => (η.1 y).compContinuousLinearMap (scaleVector n c), fun e =>
    ((scaleForm n c q).contDiff.comp_contDiffOn (η.2 e)).congr fun _ hu =>
      formInChartB_scale c η.1 hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A power of a Euclidean space has no boundary. -/
theorem boundaryless_power (n m : ℕ) : (ModelWithCorners.pi fun _ : Fin m => 𝓡 n).Boundaryless :=
  ⟨eq_univ_of_forall fun u => ⟨u, rfl⟩⟩

/-- This operator is continuous. -/
theorem continuous_scaleLinear (c : Fin m → ℝ) (q : ℕ) :
    Continuous (scaleLinear (n := n) X c q) := by
  have := boundaryless_power n m
  refine continuous_iff_continuousAt.2 fun η₀ => ?_
  refine FormSpace.tendsto_iff_tendstoUniformlyOn.2 fun e j K hK hKs => ?_
  have h := FormSpace.tendsto_iff_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 η₀)) e j K hK hKs
  have hd (η : PowerForms n m X q) {u} (hu : u ∈ K) :
      iteratedFDerivWithin ℝ j
        (formInChartB (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) e (scaleLinear X c q η).1)
          (extChartAt (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) e).target u =
      (scaleForm n c q).compContinuousMultilinearMap
        (iteratedFDerivWithin ℝ j (formInChartB (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) e η.1)
          (extChartAt (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) e).target u) :=
    (iteratedFDerivWithin_congr (fun z hz => formInChartB_scale c η.1 hz) (hKs hu) j).trans
      ((scaleForm n c q).iteratedFDerivWithin_comp_left ((η.2 e) u (hKs hu))
        (isOpen_extChartAt_target e).uniqueDiffOn (hKs hu) (mod_cast le_top))
  refine (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin j => Fin m → EuclideanSpace ℝ (Fin n)) _ _
      (scaleForm n c q)).uniformContinuous.comp_tendstoUniformlyOn h).congr
        (.of_forall fun η u hu => (hd η hu).symm)).congr_right fun u hu => (hd η₀ hu).symm

open Published3 Published3.DeRhamForms

/-- The projection of a power of a manifold to one of the factors. -/
def factor (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] (k : Fin m) :
    C^∞⟮ModelWithCorners.pi fun _ : Fin m => 𝓡 n, Fin m → X; 𝓡 n, X⟯ :=
  ⟨fun y => y k, contMDiff_pi_apply (fun _ : Fin m => 𝓡 n) k⟩

theorem mfderiv_factor (k : Fin m) (y : Fin m → X) (v : Fin m → EuclideanSpace ℝ (Fin n)) :
    (mfderiv (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (𝓡 n) (factor n X k) y v :
      EuclideanSpace ℝ (Fin n)) = v k := by
  have h := hasFDerivWithinAt_pi'.1
    (hasMFDerivAt_id (I := ModelWithCorners.pi fun _ : Fin m => 𝓡 n) y).2 k
  have h' : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (𝓡 n) (factor n X k) y
      ((ContinuousLinearMap.proj k).comp (.id ℝ _)) := ⟨(continuous_apply k).continuousAt, h⟩
  exact DFunLike.congr_fun h'.mfderiv v

/-- The product in the de Rham algebra of the pull-backs of forms on the factors. -/
theorem prod_pullback_factor {d : Fin m → ℕ} (β : ∀ k, smoothForms (𝓡 n) X (d k)) :
    (List.ofFn fun k => pullback (factor n X k) (of (𝓡 n) X (d k) (β k))).prod =
      of _ _ (∑ k, d k)
        ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩ := by
  let L : List ((q : ℕ) × smoothForms (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) q) :=
    List.ofFn fun k => ⟨d k, pullbackForm (factor n X k) (d k) (β k)⟩
  have h1 : (List.ofFn fun k => pullback (factor n X k) (of (𝓡 n) X (d k) (β k))) =
      L.map fun a => of _ _ a.1 a.2 := by
    rw [List.map_ofFn]
    simp only [pullback_of]
    rfl
  rw [h1]
  refine DFinsupp.ext fun q => Subtype.ext <| funext fun y =>
    ContinuousAlternatingMap.ext fun v => ?_
  refine (prod_map_of_apply L q y v).trans ?_
  have h2 : L.map (formAt y) = List.ofFn fun k =>
      (⟨d k, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (d k)]→L[ℝ] ℝ from
        (β k).1 (y k)).compContinuousLinearMap (ContinuousLinearMap.proj k)⟩ :
          HomForm (Fin m → EuclideanSpace ℝ (Fin n))) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn <| funext fun k => congrArg (Sigma.mk (d k)) <|
      ContinuousAlternatingMap.ext fun w =>
        congrArg ((β k).1 (y k)) (funext fun i => mfderiv_factor k y (w i))
  refine (congrArg (fun l : List (HomForm (Fin m → EuclideanSpace ℝ (Fin n))) =>
    wedgeValue l v) h2).trans ?_
  obtain rfl | hq := eq_or_ne q (∑ k, d k)
  · rw [of_apply]
    exact (wedgeForm_apply (V := Fin m → EuclideanSpace ℝ (Fin n)) _ v).symm
  · refine (wedgeValue_of_degree_ne (V := Fin m → EuclideanSpace ℝ (Fin n)) _
      (fun h => hq (h.symm.trans (degreeSum_ofFn _))) v).trans ?_
    exact congrArg (fun α : smoothForms _ _ q => α.1 y v)
      (DirectSum.of_eq_of_ne (β := fun q => smoothForms _ _ q) _ _ _ hq).symm

/-- The part of degree `q` of the forms of all degrees on a power. -/
def degreePart (n m : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [IsManifold (𝓡 n) ∞ X] (q : ℕ) :
    DeRhamForms (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) →ₗ[ℝ] PowerForms n m X q :=
  DirectSum.component ℝ ℕ (fun q => smoothForms (ModelWithCorners.pi fun _ : Fin m => 𝓡 n)
    (Fin m → X) q) q

theorem degreePart_of (η : PowerForms n m X q) : degreePart n m X q (of _ _ q η) = η :=
  of_apply η

theorem degreePart_of_ne {p q : ℕ} (h : q ≠ p) (η : PowerForms n m X p) :
    degreePart n m X q (of _ _ p η) = 0 :=
  DirectSum.of_eq_of_ne (β := fun q => smoothForms (ModelWithCorners.pi fun _ : Fin m => 𝓡 n)
    (Fin m → X) q) _ _ _ h

/-- **The kernel theorem for forms of all degrees** on a closed manifold.  Multilinear functionals
of smooth forms, one for each list of degrees, that are continuous in each form, are given by one
current on a power of the manifold, a linear functional on its smooth forms of all degrees that is
continuous in every degree: they are its values at the products of the pull-backs of the forms. -/
theorem exists_current_forall_degree [T2Space X] [CompactSpace X]
    (B : ∀ d : Fin m → ℕ, MultilinearMap ℝ (fun k => smoothForms (𝓡 n) X (d k)) ℂ)
    (hB : ∀ (d : Fin m → ℕ) (k : Fin m) (β : ∀ k, smoothForms (𝓡 n) X (d k))
      (a : ℕ → smoothForms (𝓡 n) X (d k)),
      Tendsto (fun j => (a j).1) atTop (@nhds _ (smoothFormTopology (𝓡 n) X ℝ (d k)) 0) →
        Tendsto (fun j => B d (Function.update β k (a j))) atTop (𝓝 0)) :
    ∃ γ : DeRhamForms (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) →ₗ[ℝ] ℂ,
      (∀ q, Continuous fun η : PowerForms n m X q => γ (of _ _ q η)) ∧
      ∀ (d : Fin m → ℕ) (β : ∀ k, smoothForms (𝓡 n) X (d k)),
        γ (List.ofFn fun k => pullback (factor n X k) (of (𝓡 n) X (d k) (β k))).prod = B d β := by
  have h (d : Fin m → ℕ) : ∃ T : PowerForms n m X (∑ k, d k) →L[ℝ] ℂ,
      ∀ β, T ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩ = B d β :=
    have ⟨T, hT, hTB⟩ := exists_current (B d) (hB d)
    ⟨⟨T, hT⟩, hTB⟩
  choose T hT using h
  let c : Fin m → ℝ := fun k => 2 ^ (n + 1) ^ (k : ℕ)
  let μ : (Fin m → Fin (n + 1)) → ℝ := fun d => ∏ k, c k ^ (d k : ℕ)
  have hμ : Function.Injective μ := injective_prod_pow n m
  let S (q : ℕ) : PowerForms n m X q →L[ℝ] PowerForms n m X q :=
    ⟨scaleLinear X c q, continuous_scaleLinear c q⟩
  let R (d : Fin m → Fin (n + 1)) : PowerForms n m X (∑ k, (d k : ℕ)) →L[ℝ]
      PowerForms n m X (∑ k, (d k : ℕ)) := aeval (S _) (Lagrange.basis Finset.univ μ d)
  let γ : DeRhamForms (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) →ₗ[ℝ] ℂ :=
    ∑ d : Fin m → Fin (n + 1), ((T fun k => d k).comp (R d)).toLinearMap ∘ₗ degreePart n m X _
  have hγ (θ) : γ θ = ∑ d : Fin m → Fin (n + 1), T (fun k => d k) (R d (degreePart n m X _ θ)) := by
    simp only [γ, LinearMap.sum_apply]
    rfl
  refine ⟨γ, fun q => ?_, fun d β => ?_⟩
  · simp only [hγ]
    refine continuous_finsetSum _ fun d _ => ?_
    obtain rfl | h := eq_or_ne q (∑ k, (d k : ℕ))
    · simp only [degreePart_of]
      exact ((T fun k => d k).comp (R d)).continuous
    · simp only [degreePart_of_ne h.symm, map_zero]
      exact continuous_const
  · by_cases hd : ∀ k, d k < n + 1
    · obtain ⟨d, rfl⟩ : ∃ d' : Fin m → Fin (n + 1), d = fun k => (d' k : ℕ) :=
        ⟨fun k => ⟨d k, hd k⟩, rfl⟩
      let η : PowerForms n m X (∑ k, (d k : ℕ)) :=
        ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩
      have h1 (q : ℕ) : S q (degreePart n m X q (of _ _ _ η)) =
          μ d • degreePart n m X q (of _ _ _ η) := by
        obtain rfl | h := eq_or_ne q (∑ k, (d k : ℕ))
        · rw [degreePart_of]
          exact Subtype.ext (funext fun y => blockWedge_comp_scaleVector c _)
        · rw [degreePart_of_ne h, map_zero, smul_zero]
      rw [prod_pullback_factor, hγ, Finset.sum_eq_single d]
      · rw [aeval_apply_of_eq_smul _ (h1 _), Lagrange.eval_basis_self hμ.injOn (Finset.mem_univ d),
          one_smul, degreePart_of]
        exact hT _ β
      · intro e _ he
        rw [aeval_apply_of_eq_smul _ (h1 _), Lagrange.eval_basis_of_ne he (Finset.mem_univ d),
          zero_smul, map_zero]
      · exact fun h => absurd (Finset.mem_univ d) h
    · push Not at hd
      obtain ⟨k, hk⟩ := hd
      have h0 : β k = 0 := Subtype.ext (eq_zero_of_finrank_lt (by simpa using hk) _)
      rw [List.prod_eq_zero, map_zero, (B d).map_coord_zero k h0]
      exact (List.mem_ofFn ..).2 ⟨k, by rw [h0, map_zero, map_zero]⟩

end BVBFV.Kernel

end
