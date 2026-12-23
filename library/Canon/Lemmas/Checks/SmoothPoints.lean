/-
Smooth points of complex algebraic varieties are points of complex submanifolds.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Submanifold
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Submanifold
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Smooth points of complex varieties

Let `A` be the ring of functions of a complex affine variety and `z` a finite family of generators
of it.  The values of `z` at the points of the variety form a subset of `ℂ^κ`.

## Main definitions

* `Checks.SmoothPoints.points z`: the points of the variety in the coordinates `z`.

## Main results

* `Checks.SmoothPoints.isSubmanifoldAt_of_mem_smoothLocus`: at a smooth point the points of the
  variety form a complex submanifold.
-/

open MvPolynomial FurtherNotions.WeightFiltration Topology

noncomputable section

namespace Checks.SmoothPoints

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The points of the affine variety with the ring of functions `A`, in the coordinates `z`. -/
def points {ι : Type*} (z : ι → A) : Set (ι → ℂ) :=
  Set.range fun (ψ : A →ₐ[ℂ] ℂ) i => ψ (z i)

section Submersive

variable {ι σ : Type*} [Finite σ] (P : Algebra.SubmersivePresentation ℂ A ι σ)

/-- The points are the zeros of the relations. -/
theorem mem_points_iff (x : ι → ℂ) : x ∈ points P.val ↔ ∀ j, eval x (P.relation j) = 0 := by
  have haev : ∀ q : MvPolynomial ι ℂ, aeval x q = eval x q := fun q => by
    rw [← coe_aeval_eq_eval]
    rfl
  constructor
  · rintro ⟨ψ, rfl⟩ j
    have h := congrArg ψ (P.aeval_val_relation j)
    rwa [map_zero, ← AlgHom.comp_apply, comp_aeval, ← Function.comp_def, aeval_eq_eval] at h
  · intro h
    have h₁ : RingHom.ker (aeval P.val : MvPolynomial ι ℂ →ₐ[ℂ] A) ≤
        RingHom.ker (aeval x : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) := by
      rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (haev _).trans (h j)
    have hsurj : Function.Surjective (aeval P.val : MvPolynomial ι ℂ →ₐ[ℂ] A) := fun a =>
      ⟨_, P.aeval_val_σ a⟩
    refine ⟨AlgHom.liftOfSurjective _ hsurj (aeval x) h₁, _root_.funext fun i => ?_⟩
    have h₂ := AlgHom.liftOfSurjective_apply _ hsurj (aeval x) h₁ (X i)
    rwa [aeval_X, aeval_X] at h₂

/-- The points of a variety with a submersive presentation form a submanifold. -/
theorem isSubmanifoldAt_of_submersive [Fintype ι] (ψ : A →ₐ[ℂ] ℂ) :
    IsSubmanifoldAt (points P.val) fun i => ψ (P.val i) := by
  classical
  have := Fintype.ofFinite σ
  set p : ι → ℂ := fun i => ψ (P.val i) with hp
  choose D hD hDw using fun j => exists_hasFDerivAt_eval_pderiv (P.relation j) p
  have hd : HasFDerivAt (fun y j => eval y (P.relation j)) (ContinuousLinearMap.pi D) p :=
    hasFDerivAt_pi.2 hD
  refine isSubmanifoldAt_of_equation (g := fun y j => eval y (P.relation j))
    (contDiff_pi.2 fun j => (AnalyticOnNhd.eval_mvPolynomial _).contDiff).contDiffAt ?_
    (.of_forall fun x => (mem_points_iff P x).trans funext_iff.symm)
  rw [hd.fderiv]
  let M : Matrix σ σ ℂ := Matrix.of fun i j => eval p (pderiv (P.map i) (P.relation j))
  have hM : IsUnit M.det := by
    have h₁ := P.jacobian_isUnit.map ψ
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply] at h₁
    have h₂ : (ψ.comp (aeval P.val)).mapMatrix P.jacobiMatrix = M := by
      ext i j
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply, comp_aeval]
      rfl
    rwa [← h₂, ← AlgHom.map_det]
  intro c
  refine ⟨∑ i, Matrix.vecMul c M⁻¹ i • Pi.single (P.map i) 1, _root_.funext fun j => ?_⟩
  have h₁ : Matrix.vecMul (Matrix.vecMul c M⁻¹) M j = c j := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one]
  rw [ContinuousLinearMap.pi_apply, map_sum, ← h₁, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hDw, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single (P.map i) (fun k _ hk => by simp [hk]) (by simp)]
  simp [M]

end Submersive

/-- The value of a polynomial at a point of a variety. -/
theorem eval_comp {ι : Type*} (ψ : A →ₐ[ℂ] ℂ) (x : ι → A) (Q : MvPolynomial ι ℂ) :
    eval (fun i => ψ (x i)) Q = ψ (aeval x Q) := by
  rw [← AlgHom.comp_apply, comp_aeval, ← coe_aeval_eq_eval]
  rfl

/-- Polynomials are holomorphic. -/
theorem contDiff_eval {ι : Type*} [Fintype ι] (Q : MvPolynomial ι ℂ) :
    ContDiff ℂ 1 fun x => eval x Q :=
  (AnalyticOnNhd.eval_mvPolynomial Q).contDiff

section Localisation

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {z : κ → A} {y : ι → B}

/-- Near a point at which `f` does not vanish, a variety is a submanifold if the open set on which
`f` does not vanish is one in some coordinates. -/
theorem isSubmanifoldAt_of_away (f : A) [IsLocalization.Away f B]
    (hz : Algebra.adjoin ℂ (Set.range z) = ⊤) (hy : Algebra.adjoin ℂ (Set.range y) = ⊤)
    {φ : B →ₐ[ℂ] ℂ} (h : IsSubmanifoldAt (points y) fun i => φ (y i)) :
    IsSubmanifoldAt (points z) fun i => φ (algebraMap A B (z i)) := by
  have hz' : Function.Surjective (aeval z : MvPolynomial κ ℂ →ₐ[ℂ] A) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hz]
  have hy' : Function.Surjective (aeval y : MvPolynomial ι ℂ →ₐ[ℂ] B) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hy]
  let j : A →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ A B
  obtain ⟨F, hF⟩ := hz' f
  choose k b hb using fun i => IsLocalization.Away.surj f (y i)
  choose G hG using fun i => hz' (b i)
  choose H hH using fun k => hy' (j (z k))
  obtain ⟨r, hr, hr₁, hr₂⟩ := h.exists_retract ⟨φ, rfl⟩
  have hfu (ψ : B →ₐ[ℂ] ℂ) : ψ (j f) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := B) f).map ψ).ne_zero
  -- the coordinates in terms of each other
  let g (x : κ → ℂ) (i : ι) : ℂ := eval x (G i) / eval x F ^ k i
  let l (x : ι → ℂ) (i : κ) : ℂ := eval x (H i)
  have hg (ψ : B →ₐ[ℂ] ℂ) : g (fun i => ψ (j (z i))) = fun i => ψ (y i) := by
    refine _root_.funext fun i => ?_
    have h₁ := congrArg ψ (hb i)
    rw [map_mul, map_pow] at h₁
    rw [div_eq_iff (pow_ne_zero _ ?_)]
    · exact (eval_comp (ψ.comp j) z _).trans ((congrArg (ψ.comp j) (hG i)).trans
        (h₁.symm.trans (by rw [← hF]; exact congrArg _ (congrArg (· ^ k i)
          (eval_comp (ψ.comp j) z F).symm))))
    · exact (eval_comp (ψ.comp j) z F).trans_ne (hF ▸ hfu ψ)
  have hl (ψ : B →ₐ[ℂ] ℂ) : l (fun i => ψ (y i)) = fun i => ψ (j (z i)) :=
    _root_.funext fun i => (eval_comp ψ y _).trans (congrArg ψ (hH i))
  have hF₀ : eval (fun i => φ (j (z i))) F ≠ 0 :=
    (eval_comp (φ.comp j) z F).trans_ne (hF ▸ hfu φ)
  have hgc : ContDiffAt ℂ 1 g fun i => φ (j (z i)) := contDiffAt_pi.2 fun i =>
    (contDiff_eval (G i)).contDiffAt.div ((contDiff_eval F).pow (k i)).contDiffAt
      (pow_ne_zero _ hF₀)
  have hgt : Filter.Tendsto g (𝓝 fun i => φ (j (z i))) (𝓝 fun i => φ (y i)) :=
    hg φ ▸ hgc.continuousAt
  refine isSubmanifoldAt_of_retract (r := fun x => l (r (g x))) ⟨φ.comp j, rfl⟩ ?_ ?_ ?_
  · have hlc : ContDiff ℂ 1 l := contDiff_pi.2 fun i => contDiff_eval (H i)
    have hrg : ContDiffAt ℂ 1 (r ∘ g) fun i => φ (j (z i)) :=
      ContDiffAt.comp _ (by rw [hg φ]; exact hr) hgc
    exact hlc.contDiffAt.comp _ hrg
  · filter_upwards [hgt.eventually hr₁] with x hx
    obtain ⟨ψ, hψ⟩ := hx
    exact ⟨ψ.comp j, by rw [← hψ, hl]; rfl⟩
  · filter_upwards [hgt.eventually hr₂, (contDiff_eval F).continuous.continuousAt.eventually_ne hF₀]
      with x hx hxF hxz
    obtain ⟨ψ₀, rfl⟩ := hxz
    have hu : ∀ u : Submonoid.powers f, IsUnit (ψ₀ u) := by
      rintro ⟨_, m, rfl⟩
      rw [map_pow]
      rw [eval_comp, hF] at hxF
      exact (isUnit_iff_ne_zero.2 hxF).pow m
    let ψ : B →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom hu
    have hψ (a : A) : ψ (j a) = ψ₀ a := IsLocalization.lift_eq _ a
    have h₁ : (fun i => ψ₀ (z i)) = fun i => ψ (j (z i)) := _root_.funext fun i => (hψ _).symm
    beta_reduce at hx ⊢
    rw [h₁, hg] at hx ⊢
    rw [hx ⟨ψ, rfl⟩, hl]

end Localisation

/-- **A smooth point of a complex affine variety is a point of a complex submanifold**: near it the
points of the variety, in the coordinates given by generators of the ring of functions, are the
zeros of holomorphic functions with independent differentials. -/
theorem isSubmanifoldAt_of_mem_smoothLocus {κ : Type*} [Fintype κ] {z : κ → A}
    (hz : Algebra.adjoin ℂ (Set.range z) = ⊤) {φ : A →ₐ[ℂ] ℂ}
    (hφ : ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ ∈ Algebra.smoothLocus ℂ A) :
    IsSubmanifoldAt (points z) fun i => φ (z i) := by
  have : Algebra.FiniteType ℂ A := ⟨⟨(Set.finite_range z).toFinset, by simpa using hz⟩⟩
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.1 this
  have := RingHom.ker_isPrime φ
  have : Algebra.IsSmoothAt ℂ (RingHom.ker φ) := hφ
  obtain ⟨f, hf, hB⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ (RingHom.ker φ)
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hB.out
  have := Fintype.ofFinite ι
  have hu : ∀ u : Submonoid.powers f, IsUnit (φ u) := by
    rintro ⟨_, m, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.2 hf).pow m
  let ψ : Localization.Away f →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom hu
  have hψ (a : A) : ψ (algebraMap A _ a) = φ a := IsLocalization.lift_eq _ a
  have hP : Algebra.adjoin ℂ (Set.range P.val) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    exact fun a => ⟨_, P.aeval_val_σ a⟩
  simpa only [hψ] using isSubmanifoldAt_of_away f hz hP (isSubmanifoldAt_of_submersive P ψ)

end Checks.SmoothPoints
