/-
Point bases of the space of the torus at roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Torus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Point bases of the space of the torus

The pairings with the indicators of the sets of residues identify the space of the torus with the
functions on these sets, and an eigenvector at a point with a multiple of the indicator of its set.
So bases of eigenvectors have one vector for each set, the Fourier transform has in them the
entries `W_ν f(ν⁻¹) / P_ν(t^ρ)`, with `W_ν` the weight of the set, and the twist is diagonal.

## Main definitions

* `DAHA.TypeA.setWeight q β n S`: the weight of a set of residues.
* `DAHA.TypeA.pointCoefficient r v β M`: the pairings with the indicators.

## Main results

* `DAHA.TypeA.exists_torusEquiv`: the identification.
* `DAHA.TypeA.exists_torus_basis`, `DAHA.TypeA.torus_basis_bijective`: the bases of eigenvectors.
* `DAHA.TypeA.fourier_apply_basis`, `DAHA.TypeA.twist_apply_eigenvector`: `S` and `T` in such a
  basis.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n M β : ℕ} [NeZero M] {q r v A₀ : Kˣ}
  {P : (Fin (n + 1) → ZMod M) → Laurent K n}

/-! ### Sets of residues -/

omit [NeZero M] in
/-- Injective tuples with one image are permutations of each other. -/
theorem exists_perm_of_image_eq {p p' : Fin (n + 1) → ZMod M} (hp : Function.Injective p)
    (h : univ.image p = univ.image p') : ∃ σ : Equiv.Perm (Fin (n + 1)), p = p' ∘ σ := by
  have hex : ∀ a, ∃ b, p' b = p a := fun a => by
    have ha : p a ∈ univ.image p' := by rw [← h]; exact mem_image_of_mem p (mem_univ a)
    simpa using ha
  choose σ hσ using hex
  have hinj : Function.Injective σ := fun a b hab => hp (by rw [← hσ a, ← hσ b, hab])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj),
    funext fun a => (hσ a).symm⟩

/-- The set of an admissible point. -/
theorem image_mem_admissibleSets {p : Fin (n + 1) → ZMod M} (hp : IsAdmissiblePoint β p) :
    univ.image p ∈ admissibleSets n M β := by
  classical
  exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, hp⟩, rfl⟩

omit [NeZero M] in
/-- A symmetric polynomial takes one value at the orders of a point. -/
theorem evalPoint_comp_perm (p : Fin (n + 1) → ZMod M) (σ : Equiv.Perm (Fin (n + 1)))
    {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    evalPoint (pointCoord q v (p ∘ σ)) f = evalPoint (pointCoord q v p) f :=
  algHom_apply_eq_of_symmetric hf σ fun j => by
    rw [evalPoint_mon_eps, evalPoint_mon_eps]
    rfl

omit [NeZero M] in
/-- A symmetric polynomial takes one value at the admissible points of a set. -/
theorem evalPoint_eq_of_image_eq {p p' : Fin (n + 1) → ZMod M} (hp : Function.Injective p)
    (h : univ.image p = univ.image p') {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    evalPoint (pointCoord q v p) f = evalPoint (pointCoord q v p') f := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_image_eq hp h
  exact evalPoint_comp_perm p' σ hf

omit [NeZero M] in
/-- An eigenvector at a point is one at each of its orders. -/
theorem IsPointEigenvector.comp_perm {p : Fin (n + 1) → ZMod M} {Q : Laurent K n}
    (h : IsPointEigenvector q v p Q) (σ : Equiv.Perm (Fin (n + 1))) :
    IsPointEigenvector q v (p ∘ σ) Q :=
  ⟨h.1, h.2.1, fun b hb => by rw [h.2.2 b hb, evalPoint_comp_perm p σ hb]⟩

/-- The indicator of a set is symmetric. -/
theorem simpleSwap_setIndicator (q v : Kˣ) (S : Finset (ZMod M)) (i : Fin n) :
    simpleSwap i (setIndicator q v S : Laurent K n) = setIndicator q v S := by
  rw [setIndicator, map_smul, map_prod]
  congr 1
  exact prod_congr rfl fun a _ => simpleSwap_prod_sub _ i

open Classical in
/-- The total weight of the admissible points of a set. -/
def setWeight (q : Kˣ) (β n : ℕ) (S : Finset (ZMod M)) : K :=
  ∑ p ∈ (univ : Finset (Fin (n + 1) → ZMod M)).filter
    (fun p => IsAdmissiblePoint β p ∧ univ.image p = S), pointWeight q β p

/-- The weight of the set of `t^(-ρ)` is that of the point. -/
theorem setWeight_rhoPoint (hβ : 0 < β) (hM : β * (n + 1) < M) :
    setWeight q β n (univ.image (rhoPoint n M β)) = pointWeight q β (rhoPoint n M β) := by
  classical
  refine sum_eq_single_of_mem _
    (mem_filter.2 ⟨mem_univ _, isAdmissiblePoint_rhoPoint hM, rfl⟩) fun p hp hne => ?_
  obtain ⟨-, hp, himage⟩ := mem_filter.1 hp
  obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (hp.injective hβ) himage
  exact absurd (eq_rhoPoint_of_perm hβ hM σ hσ hp) hne

/-! ### The coordinates -/

/-- The pairings of a symmetric polynomial with the indicators of the sets of residues. -/
def pointCoefficient (r v : Kˣ) (β M : ℕ) [NeZero M] :
    symmetricLaurent K n →ₗ[K] ({S // S ∈ admissibleSets n M β} → K) :=
  LinearMap.pi fun S =>
    (scaledEvaluation n (r ^ 2) 1 v) ∘ₗ
      LinearMap.mulLeft K (yLaurent (setIndicator (r ^ 2) v S.1)) ∘ₗ
        (scaledOfLaurent (K := K) (n := n) (q := r ^ 2) (e := 1) (v := v)).toLinearMap ∘ₗ
          (symmetricLaurent K n).val.toLinearMap

/-- A pairing with an indicator. -/
theorem pointCoefficient_apply (g : symmetricLaurent K n)
    (S : {S // S ∈ admissibleSets n M β}) :
    pointCoefficient r v β M g S =
      scaledEvaluation n (r ^ 2) 1 v
        (yLaurent (setIndicator (r ^ 2) v S.1) * scaledOfLaurent (g : Laurent K n)) :=
  rfl

variable (hβ : 0 < β) (hM : β * (n + 1) < M) (hq : IsPrimitiveRoot (r ^ 2) M)
  (ht : v ^ 2 = (r ^ 2) ^ β)
  (hP : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p))

include hβ hq in
/-- The coordinates of an eigenvector. -/
theorem IsPointEigenvector.pointCoefficient_eq {p : Fin (n + 1) → ZMod M}
    (hp : IsAdmissiblePoint β p) {Q : symmetricLaurent K n}
    (hQ : IsPointEigenvector (r ^ 2) v p (Q : Laurent K n)) :
    pointCoefficient r v β M Q =
      evalRho v (Q : Laurent K n) • Pi.single ⟨univ.image p, image_mem_admissibleSets hp⟩ 1 := by
  classical
  funext S
  rw [pointCoefficient_apply, hQ.pairing (simpleSwap_setIndicator (r ^ 2) v S.1),
    evalPoint_setIndicator hβ hq S.2 hp, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  simp only [Subtype.ext_iff, eq_comm (a := (S : Finset (ZMod M)))]
  split_ifs <;> simp

include hβ hM hq ht hP in
/-- The coordinates are zero exactly on the kernel of the pairing. -/
theorem ker_pointCoefficient :
    LinearMap.ker (pointCoefficient r v β M : symmetricLaurent K n →ₗ[K] _) =
      evaluationKernel n r v := by
  classical
  ext g
  have hg := mem_symmetricLaurent.1 g.2
  rw [LinearMap.mem_ker, mem_evaluationKernel_iff hβ hM hq ht hP]
  refine ⟨fun h => (mem_vanishingSubmodule_iff_pairing hβ hM hq ht hP hg).2 fun f hf => ?_,
    fun h => funext fun S => pairing_eq_zero_of_mem hβ hM hq ht _ h⟩
  set F : Finset (ZMod M) → K := fun S =>
    if hS : S ∈ admissibleSets n M β then
      evalPoint (pointCoord (r ^ 2) v (mem_image.1 hS).choose) f else 0
  set f' : Laurent K n := setInterpolation (r ^ 2) v β F
  have hf' : ∀ i, simpleSwap i f' = f' := simpleSwap_setInterpolation F
  have hd : f - f' ∈ vanishingSubmodule (r ^ 2) v β M := fun p hp => by
    have hS := image_mem_admissibleSets hp
    rw [map_sub, evalPoint_setInterpolation hβ hq F hp, sub_eq_zero]
    simp only [F, dif_pos hS]
    exact evalPoint_eq_of_image_eq (hp.injective hβ) (mem_image.1 hS).choose_spec.2.symm hf
  have hv := sq_ne_one_of_isPrimitiveRoot (K := K) hβ hM hq ht
  have h1 : scaledEvaluation n (r ^ 2) 1 v (yLaurent (f - f') * scaledOfLaurent (g : Laurent K n)) = 0 := by
    rw [evaluation_yLaurent_mul_ofLaurent_comm hv (fun i => by rw [map_sub, hf, hf']) hg]
    exact pairing_eq_zero_of_mem hβ hM hq ht _ hd
  have h2 : scaledEvaluation n (r ^ 2) 1 v (yLaurent f' * scaledOfLaurent (g : Laurent K n)) = 0 := by
    simp only [f', setInterpolation, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    refine sum_eq_zero fun S hS => ?_
    have hS' := congrFun h ⟨S, hS⟩
    rw [pointCoefficient_apply, Pi.zero_apply] at hS'
    rw [hS', smul_zero]
  rw [← sub_add_cancel f f', map_add, add_mul, map_add, h1, h2, add_zero]

include hβ hq hP in
/-- All coordinates occur. -/
theorem pointCoefficient_surjective :
    Function.Surjective (pointCoefficient r v β M : symmetricLaurent K n →ₗ[K] _) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
  rintro x ⟨⟨S, hS⟩, rfl⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hS
  obtain ⟨-, hp⟩ := mem_filter.1 hp
  have h := (hP p hp).pointCoefficient_eq hβ hq hp
    (Q := ⟨P p, mem_symmetricLaurent.2 (hP p hp).1⟩)
  rw [SetLike.mem_coe, LinearMap.mem_range, Pi.basisFun_apply]
  refine ⟨(evalRho v (P p))⁻¹ • ⟨P p, mem_symmetricLaurent.2 (hP p hp).1⟩, ?_⟩
  rw [map_smul, h, smul_smul, inv_mul_cancel₀ (hP p hp).2.1, one_smul]

include hβ hM hq ht hP in
/-- **The space of the torus is the space of functions on the sets of residues.** -/
theorem exists_torusEquiv :
    ∃ e : TorusSpace n r v ≃ₗ[K] ({S // S ∈ admissibleSets n M β} → K),
      ∀ g, e (Submodule.Quotient.mk g) = pointCoefficient r v β M g :=
  ⟨(Submodule.quotEquivOfEq _ _ (ker_pointCoefficient hβ hM hq ht hP).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (pointCoefficient_surjective hβ hq hP)), fun _ => rfl⟩

include hβ hM hq ht hP in
/-- The space of the torus is finite-dimensional. -/
theorem finiteDimensional_torusSpace : FiniteDimensional K (TorusSpace n r v) := by
  obtain ⟨e, -⟩ := exists_torusEquiv hβ hM hq ht hP
  exact LinearEquiv.finiteDimensional e.symm

variable {ι : Type*} [Fintype ι] {p : ι → Fin (n + 1) → ZMod M} {Q : ι → symmetricLaurent K n}
  (hp : ∀ i, IsAdmissiblePoint β (p i))
  (hQ : ∀ i, IsPointEigenvector (r ^ 2) v (p i) (Q i : Laurent K n))

omit [Fintype ι] in
include hβ hM hq ht hP hQ in
/-- Eigenvectors with one for each set form a basis. -/
theorem exists_torus_basis
    (hbij : Function.Bijective fun i =>
      (⟨univ.image (p i), image_mem_admissibleSets (hp i)⟩ : {S // S ∈ admissibleSets n M β})) :
    ∃ b : Module.Basis ι K (TorusSpace n r v), ∀ i, b i = Submodule.Quotient.mk (Q i) := by
  obtain ⟨e, he⟩ := exists_torusEquiv hβ hM hq ht hP
  refine ⟨(((Pi.basisFun K _).map e.symm).reindex (Equiv.ofBijective _ hbij).symm).unitsSMul
    fun i => Units.mk0 _ (hQ i).2.1, fun i => e.injective ?_⟩
  rw [he, (hQ i).pointCoefficient_eq hβ hq (hp i), Module.Basis.unitsSMul_apply,
    Module.Basis.reindex_apply, Module.Basis.map_apply, Units.smul_def, map_smul,
    LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  rfl

omit [Fintype ι] in
include hβ hM hq ht hP hQ in
/-- A basis of eigenvectors has one for each set. -/
theorem torus_basis_bijective (b : Module.Basis ι K (TorusSpace n r v))
    (hb : ∀ i, b i = Submodule.Quotient.mk (Q i)) :
    Function.Bijective fun i =>
      (⟨univ.image (p i), image_mem_admissibleSets (hp i)⟩ : {S // S ∈ admissibleSets n M β}) := by
  classical
  obtain ⟨e, he⟩ := exists_torusEquiv hβ hM hq ht hP
  have hc : ∀ i, e (b i) = evalRho v (Q i : Laurent K n) •
      Pi.single ⟨univ.image (p i), image_mem_admissibleSets (hp i)⟩ 1 := fun i => by
    rw [hb, he, (hQ i).pointCoefficient_eq hβ hq (hp i)]
  refine ⟨fun i j hij => ?_, fun S => ?_⟩
  · by_contra hne
    have h : evalRho v (Q j : Laurent K n) • b i = evalRho v (Q i : Laurent K n) • b j := by
      refine e.injective ?_
      rw [map_smul, map_smul, hc, hc, smul_smul, smul_smul, mul_comm]
      exact congrArg (fun S => (_ : K) • Pi.single S (1 : K)) hij
    have h' := congrArg (fun z => b.repr z i) h
    simp [Ne.symm hne] at h'
    exact (hQ j).2.1 h'
  · by_contra hS
    push Not at hS
    have h0 : (LinearMap.proj S).comp e.toLinearMap = 0 := b.ext fun i => by
      simp [hc, Ne.symm (hS i)]
    have := LinearMap.congr_fun h0 (e.symm (Pi.single S 1))
    simp at this

omit [Fintype ι] in
include hP in
/-- The coordinates of a Fourier transform. -/
theorem pointCoefficient_fourierMap (hβ : 0 < β) (hq : IsPrimitiveRoot (r ^ 2) M)
    {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {g : symmetricLaurent K n}
    (hg : (g : Laurent K n) = fourierMap (r ^ 2) v β P f) {p₀ : Fin (n + 1) → ZMod M}
    (hp₀ : IsAdmissiblePoint β p₀) :
    pointCoefficient r v β M g ⟨univ.image p₀, image_mem_admissibleSets hp₀⟩ =
      setWeight (r ^ 2) β n (univ.image p₀) *
        evalPoint (pointCoord (r ^ 2) v p₀) (invertVars f) := by
  classical
  rw [pointCoefficient_apply, hg, pairing_fourierMap hP hf (simpleSwap_setIndicator _ _ _),
    weightSum_apply, setWeight, sum_mul, ← filter_filter]
  refine (sum_congr rfl fun p hp => ?_).trans (sum_filter _ _).symm
  obtain ⟨-, hp⟩ := mem_filter.1 hp
  rw [map_mul, evalPoint_setIndicator hβ hq (image_mem_admissibleSets hp₀) hp]
  split_ifs with h
  · rw [one_mul, evalPoint_eq_of_image_eq (hp.injective hβ) h (simpleSwap_invertVars hf)]
  · rw [zero_mul, mul_zero]

include hβ hM hq ht hP hp hQ in
/-- **The Fourier transform in a basis of eigenvectors.** -/
theorem fourier_apply_basis {S : Module.End K (TorusSpace n r v)}
    (hS : InducesOnTorus (fourierMap (r ^ 2) v β P) S) (b : Module.Basis ι K (TorusSpace n r v))
    (hb : ∀ i, b i = Submodule.Quotient.mk (Q i)) (f : symmetricLaurent K n) :
    S (Submodule.Quotient.mk f) = ∑ i,
      (setWeight (r ^ 2) β n (univ.image (p i)) *
        evalPoint (pointCoord (r ^ 2) v (p i)) (invertVars (f : Laurent K n)) /
          evalRho v (Q i : Laurent K n)) • b i := by
  classical
  obtain ⟨e, he⟩ := exists_torusEquiv hβ hM hq ht hP
  obtain ⟨g, hg, hSf⟩ := hS f
  have hbij := torus_basis_bijective hβ hM hq ht hP hp hQ b hb
  refine e.injective (funext fun T => ?_)
  obtain ⟨j, rfl⟩ := hbij.2 T
  rw [hSf, he, map_sum, Finset.sum_apply, sum_eq_single j (fun i _ hij => ?_) (by simp),
    map_smul, hb, he, (hQ j).pointCoefficient_eq hβ hq (hp j),
    pointCoefficient_fourierMap hP hβ hq (mem_symmetricLaurent.1 f.2) hg (hp j)]
  · simp [div_mul_cancel₀ _ (hQ j).2.1]
  · rw [map_smul, hb, he, (hQ i).pointCoefficient_eq hβ hq (hp i)]
    have hne := fun h => hij (hbij.1 h)
    simp [Ne.symm hne]

omit [Fintype ι] in
include hβ hM hq ht hP in
/-- The twist multiplies the coordinate of a set by the value of the Gaussian at its reflection. -/
theorem pointCoefficient_twistMap {f g : symmetricLaurent K n}
    (hg : (g : Laurent K n) = twistMap (r ^ 2) v A₀ β P f) {p₀ : Fin (n + 1) → ZMod M}
    (hp₀ : IsAdmissiblePoint β p₀) :
    pointCoefficient r v β M g ⟨univ.image p₀, image_mem_admissibleSets hp₀⟩ =
      (∏ j, ((gaussianFactor (r ^ 2) A₀ (((β * n : ℕ) : ZMod M) - p₀ j) : Kˣ) : K)) *
        pointCoefficient r v β M f ⟨univ.image p₀, image_mem_admissibleSets hp₀⟩ := by
  classical
  have hc : r * r = r ^ 2 := (sq r).symm
  obtain ⟨h, hh, hhf⟩ := exists_fourierMap_eq hβ hM hq ht hP hc (mem_symmetricLaurent.1 f.2)
  have hΓ : ∀ l, simpleSwap l (gaussianPoly M (r ^ 2) v A₀ β : Laurent K n) =
      gaussianPoly M (r ^ 2) v A₀ β := fun l => simpleSwap_setInterpolation _ l
  have hΓh : ∀ l, simpleSwap l (gaussianPoly M (r ^ 2) v A₀ β * h) =
      gaussianPoly M (r ^ 2) v A₀ β * h := fun l => by rw [map_mul, hΓ, hh]
  have key : ∀ a b : symmetricLaurent K n,
      (a : Laurent K n) - b ∈ vanishingSubmodule (r ^ 2) v β M →
      pointCoefficient r v β M a = pointCoefficient r v β M b := fun a b hab => by
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_pointCoefficient hβ hM hq ht hP,
      mem_evaluationKernel_iff hβ hM hq ht hP]
    exact hab
  rw [← key ⟨_, mem_symmetricLaurent.2 (simpleSwap_fourierMap hP hh)⟩ f hhf,
    key g ⟨_, mem_symmetricLaurent.2 (simpleSwap_fourierMap hP hΓh)⟩ ?_,
    pointCoefficient_fourierMap hP hβ hq hΓh rfl hp₀,
    pointCoefficient_fourierMap hP hβ hq hh rfl hp₀, map_mul, map_mul,
    evalPoint_invertVars hq.pow_eq_one ht hΓ, evalPoint_gaussianPoly hβ hq hp₀.reflect,
    ← Equiv.prod_comp Fin.revPerm fun j =>
      ((gaussianFactor (r ^ 2) A₀ (((β * n : ℕ) : ZMod M) - p₀ j) : Kˣ) : K)]
  · exact mul_left_comm _ _ _
  · rw [hg]
    have h1 := twistMap_mem (A := A₀) hβ hM hq ht hP
      (fun l => by rw [map_sub, simpleSwap_fourierMap hP hh, mem_symmetricLaurent.1 f.2]) hhf
    rw [map_sub] at h1
    have h2 := twistMap_fourierMap (A := A₀) hβ hM hq ht hP hc hh
    convert sub_mem h2 h1 using 1
    abel

include hβ hM hq ht hP in
/-- **The twist multiplies an eigenvector by the Gaussian.** -/
theorem twist_apply_eigenvector {W : Module.End K (TorusSpace n r v)}
    (hW : InducesOnTorus (twistMap (r ^ 2) v A₀ β P) W) {p : Fin (n + 1) → ZMod M}
    (hp : IsAdmissiblePoint β p) {Q : symmetricLaurent K n}
    (hQ : IsPointEigenvector (r ^ 2) v p (Q : Laurent K n)) :
    W (Submodule.Quotient.mk Q) =
      (∏ j, ((gaussianFactor (r ^ 2) A₀ (((β * n : ℕ) : ZMod M) - p j) : Kˣ) : K)) •
        Submodule.Quotient.mk Q := by
  classical
  obtain ⟨e, he⟩ := exists_torusEquiv hβ hM hq ht hP
  obtain ⟨g, hg, hWg⟩ := hW Q
  refine e.injective (funext fun T => ?_)
  obtain ⟨p₀, hp₀, hT⟩ := mem_image.1 T.2
  obtain ⟨-, hp₀⟩ := mem_filter.1 hp₀
  obtain rfl : T = ⟨univ.image p₀, image_mem_admissibleSets hp₀⟩ := Subtype.ext hT.symm
  rw [hWg, map_smul, he, he, Pi.smul_apply, smul_eq_mul,
    pointCoefficient_twistMap hβ hM hq ht hP hg hp₀]
  rcases eq_or_ne (univ.image p) (univ.image p₀) with h | h
  · congr 1
    obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (hp₀.injective hβ) h.symm
    simp only [hσ, Function.comp_apply]
    exact Equiv.prod_comp σ fun j =>
      ((gaussianFactor (r ^ 2) A₀ (((β * n : ℕ) : ZMod M) - p j) : Kˣ) : K)
  · simp [hQ.pointCoefficient_eq hβ hq hp, Ne.symm h]

end DAHA.TypeA

end
