import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# Embeddings and the shift of `ℝ^∞`

A map `j` from a manifold to `ℝ^r × ℝ^n` is moved off the hyperplane of `ℝ^∞` by putting a
coordinate with the value `1` in front: the new map to `ℝ^(r+1) × ℝ^n` has, in `ℝ^∞ × ℝ^n`, the
image of `j` moved by the shift of sequences, and its differential is that of `j` with the
coordinate `0` in front.  Conversely a map whose first coordinate in `ℝ^∞` is constant is the
shift of the map of its other coordinates.  These are the facts that the comparison of the
closed manifolds with the manifolds with boundary in the bordisms with coloured boundary uses.

## Main definitions

* `HigherBord.consProd a r n`: the affine map `ℝ^r × ℝ^n → ℝ^(r+1) × ℝ^n` that puts `a` in
  front, and `HigherBord.consCLM r n`, its linear part.
* `HigherBord.tailCLM r n`: the linear map of `ℝ^r × ℝ^n` that forgets the first coordinate of
  `ℝ^r` and moves the others one place down, and `HigherBord.headCLM r n`, the first coordinate
  in `ℝ^∞`.
-/

open scoped ContDiff Manifold

namespace HigherBord

/-- The first coordinate in `ℝ^∞` of the shift that puts `a` in front. -/
theorem shiftInf_zero (a : ℝ) (v : ℕ → ℝ) : shiftInf a v 0 = a := rfl

/-- Extension by zero of a vector with `a` put in front is the shift by `a` of the extension by
zero. -/
theorem extendZero_cons {r : ℕ} (a : ℝ) (v : Fin r → ℝ) :
    extendZero (r + 1) (Fin.cons a v) = shiftInf a (extendZero r v) := by
  rw [extendZero_eq_shiftInf (Fin.cons a v) (Fin.cons_zero _ _)]
  congr 2

/-- The linear map `ℝ^r × ℝ^n → ℝ^(r+1) × ℝ^n` that puts the coordinate `0` in front. -/
def consCLM (r n : ℕ) : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin (r + 1) → ℝ) × (Fin n → ℝ)) :=
  ((ContinuousLinearMap.pi fun i : Fin (r + 1) =>
      Fin.cases (motive := fun _ => (Fin r → ℝ) →L[ℝ] ℝ) 0
        (fun i => ContinuousLinearMap.proj i) i).comp
    (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ))

/-- The linear map that puts `0` in front, in coordinates. -/
theorem consCLM_apply (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    consCLM r n u = (Fin.cons 0 u.1, u.2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [consCLM]
  · simp [consCLM]

/-- The affine map `ℝ^r × ℝ^n → ℝ^(r+1) × ℝ^n` that puts the coordinate `a` in front. -/
def consProd (a : ℝ) (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    (Fin (r + 1) → ℝ) × (Fin n → ℝ) :=
  (Fin.cons a u.1, u.2)

/-- The affine map that puts `a` in front is a translate of its linear part. -/
theorem consProd_eq (a : ℝ) (r n : ℕ) :
    consProd a r n = fun u => (Fin.cons a 0, 0) + consCLM r n u := by
  funext u
  rw [consCLM_apply]
  refine Prod.ext (funext fun i => ?_) (by simp [consProd])
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [consProd]
  · simp [consProd]

/-- Putting a coordinate in front is injective. -/
theorem consProd_injective (a : ℝ) (r n : ℕ) : Function.Injective (consProd a r n) := by
  intro u u' h
  have h1 : (Fin.cons a u.1 : Fin (r + 1) → ℝ) = Fin.cons a u'.1 := congrArg Prod.fst h
  have h2 : (consProd a r n u).2 = (consProd a r n u').2 := congrArg Prod.snd h
  exact Prod.ext (Fin.cons_right_injective (α := fun _ => ℝ) a h1) h2

/-- The linear map that puts `0` in front is injective. -/
theorem consCLM_injective (r n : ℕ) : Function.Injective (consCLM r n) := by
  intro u u' h
  rw [consCLM_apply, consCLM_apply] at h
  exact consProd_injective 0 r n h

/-- The point of `ℝ^∞ × ℝ^n` of a point with `a` put in front is the shift of the point. -/
theorem toInf_consProd (a : ℝ) (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) (s : ExtSimplex 0) :
    Total.toInf ((consProd a r n u).1, (consProd a r n u).2, s) =
      (shiftInf a (Total.toInf (u.1, u.2, s)).1, (Total.toInf (u.1, u.2, s)).2) :=
  Prod.ext (extendZero_cons a u.1) rfl

/-- The vector of `ℝ^∞ × ℝ^n` of a vector with `0` put in front is the shift of the vector. -/
theorem extendZeroProd_consCLM (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    (extendZero (r + 1) (consCLM r n u).1, (consCLM r n u).2) =
      (shiftInf 0 (extendZero r u.1), u.2) := by
  rw [consCLM_apply]
  exact Prod.ext (extendZero_cons 0 u.1) rfl

/-- The linear map of `ℝ^r × ℝ^n` that forgets the first coordinate of `ℝ^r`, moves the others
one place down and fills the last place with `0`. -/
def tailCLM (r n : ℕ) : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin r → ℝ) × (Fin n → ℝ)) :=
  ((ContinuousLinearMap.pi fun i : Fin r =>
      if h : (i : ℕ) + 1 < r then ContinuousLinearMap.proj (⟨(i : ℕ) + 1, h⟩ : Fin r) else 0).comp
    (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ))

/-- The first coordinate in `ℝ^∞` of a vector of `ℝ^r × ℝ^n`, as a linear map. -/
def headCLM (r n : ℕ) : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  if h : 0 < r then
    (ContinuousLinearMap.proj (⟨0, h⟩ : Fin r)).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ))
  else 0

/-- The first coordinate in `ℝ^∞`, as a linear map, in coordinates. -/
theorem headCLM_apply (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    headCLM r n u = extendZero r u.1 0 := by
  by_cases h : 0 < r <;> simp [headCLM, extendZero, h]

/-- A vector of `ℝ^r`, in `ℝ^∞`, is its first coordinate put in front of its other
coordinates. -/
theorem shiftInf_extendZero_tailCLM (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    shiftInf (extendZero r u.1 0) (extendZero r (tailCLM r n u).1) = extendZero r u.1 := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    show extendZero r (tailCLM r n u).1 i = extendZero r u.1 (i + 1)
    by_cases hi : i + 1 < r
    · have hi' : i < r := by omega
      simp [extendZero, tailCLM, hi, hi']
    · by_cases hi' : i < r
      · simp [extendZero, tailCLM, hi, hi']
      · simp [extendZero, hi, hi']

/-- The second component is kept when the first coordinate is forgotten. -/
theorem tailCLM_snd (r n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) : (tailCLM r n u).2 = u.2 := rfl

/-- Two vectors of `ℝ^r × ℝ^n` with the same first coordinate in `ℝ^∞` and the same other
coordinates are equal. -/
theorem eq_of_tailCLM_eq {r n : ℕ} {u u' : (Fin r → ℝ) × (Fin n → ℝ)}
    (h0 : extendZero r u.1 0 = extendZero r u'.1 0) (h : tailCLM r n u = tailCLM r n u') :
    u = u' := by
  refine Prod.ext (extendZero_injective r ?_) ?_
  · rw [← shiftInf_extendZero_tailCLM r n u, ← shiftInf_extendZero_tailCLM r n u', h0, h]
  · rw [← tailCLM_snd r n u, ← tailCLM_snd r n u', h]

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The differential of a map to a normed space followed by a continuous linear map. -/
theorem mfderiv_clm_comp (L : F →L[ℝ] F') {j : M → F} {m : M}
    (hj : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, F) j m) (v : TangentSpace (𝓡∂ n) m) :
    mfderiv (𝓡∂ n) 𝓘(ℝ, F') (L ∘ j) m v = L (mfderiv (𝓡∂ n) 𝓘(ℝ, F) j m v) := by
  rw [mfderiv_comp m ((L.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)) hj]
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

/-- The differential of a map to `ℝ^r × ℝ^n` followed by putting a coordinate in front is the
differential with the coordinate `0` in front. -/
theorem mfderiv_consProd_comp (a : ℝ) {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {m : M}
    (hj : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m)
    (v : TangentSpace (𝓡∂ n) m) :
    mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin n → ℝ)) (consProd a r n ∘ j) m v =
      consCLM r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v) := by
  have h2 : HasMFDerivAt 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
      𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin n → ℝ)) (consProd a r n) (j m) (consCLM r n) := by
    rw [consProd_eq]
    exact ((consCLM r n).hasFDerivAt.const_add _).hasMFDerivAt
  rw [(h2.comp m hj.hasMFDerivAt).mfderiv]
  rfl

/-- A map to `ℝ^r × ℝ^n` followed by putting a coordinate in front is smooth. -/
theorem contMDiff_consProd_comp (a : ℝ) {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin n → ℝ)) ∞ (consProd a r n ∘ j) := by
  rw [consProd_eq]
  exact contMDiff_const.add ((consCLM r n).contMDiff.comp hj)

end HigherBord
