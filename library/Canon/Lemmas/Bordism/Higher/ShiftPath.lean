import Canon.Lemmas.Bordism.Higher.FibrePreimage
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.Higher.StrShift
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The straight path from the identity of `ℝ^∞` to a shift

The straight path from the identity of `ℝ^∞` to the shift that puts the constant `c` in front
consists of affine maps that are injective on finitely supported sequences, and at a positive
time two of them with different constants have no value in common. So it moves a family of
bordisms through families of bordisms, and several bordisms with different constants into
pairwise disjoint ones. This is the motion of `ℝ^∞` behind the disjoint union of bordisms.

On `ℝ^r` the path takes values in `ℝ^(r+1)`, and there it extends to a smooth path of linear
automorphisms followed by translations, so that `HigherBord.PBordSimplex.fibrePreimage` applies.

## Main definitions

* `HigherBord.shiftPath t c`: the point at time `t` of the path.
* `HigherBord.shiftSet w c M`: a subset of `ℝ^∞ × ℝ^d × |Δ^l|_e` moved along the path, at the
  time given over the extended simplex by the smooth step of the affine function with values `w`
  at the vertices.

## Main results

* `HigherBord.PBordSimplex.exists_shiftSet`: the moved set of a family is that of a family.
* `HigherBord.disjoint_shiftSet`: disjoint families stay disjoint when moved with different
  constants.
-/

open scoped ContDiff

namespace HigherBord

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The point at time `t` of the straight path from a sequence to its shift by `c`. -/
def shiftPath (t c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ := fun i => (1 - t) * v i + t * shiftInf c v i

/-- The path starts at the identity. -/
theorem shiftPath_zero (c : ℝ) (v : ℕ → ℝ) : shiftPath 0 c v = v := by
  funext i
  simp [shiftPath]

/-- The path ends at the shift. -/
theorem shiftPath_one (c : ℝ) (v : ℕ → ℝ) : shiftPath 1 c v = shiftInf c v := by
  funext i
  simp [shiftPath]

/-- At a nonzero time the point determines the constant and the finitely supported sequence
that is moved. -/
theorem shiftPath_injective {t c c' : ℝ} (ht : t ≠ 0) {v v' : Fin r → ℝ}
    (h : shiftPath t c (extendZero r v) = shiftPath t c' (extendZero r v')) :
    c = c' ∧ v = v' := by
  have hsucc : ∀ i, (1 - t) * (extendZero r v (i + 1) - extendZero r v' (i + 1)) +
      t * (extendZero r v i - extendZero r v' i) = 0 := fun i => by
    have := congrFun h (i + 1)
    simp only [shiftPath, shiftInf] at this
    linear_combination this
  have hu : ∀ j i, r ≤ i + j → extendZero r v i - extendZero r v' i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; simp [extendZero, Nat.not_lt.2 (show r ≤ i by omega)]
    | succ j ih =>
      intro i hi
      have h' := hsucc i
      rw [ih (i + 1) (by omega), mul_zero, zero_add] at h'
      exact (mul_eq_zero.1 h').resolve_left ht
  have hv : v = v' :=
    extendZero_injective r (funext fun i => sub_eq_zero.1 (hu r i (Nat.le_add_left r i)))
  refine ⟨?_, hv⟩
  have h0 := congrFun h 0
  simp only [shiftPath, shiftInf, hv] at h0
  exact mul_left_cancel₀ ht (by linarith)

/-- A vector on which the kernel of the transpose of the path is spanned: at time `t` its
coordinates are `(-1)^j (1 - t)^j t^(r - j)`. -/
private def pathCovector (r : ℕ) (t : ℝ) (j : Fin (r + 1)) : ℝ :=
  (-1) ^ (j : ℕ) * (1 - t) ^ (j : ℕ) * t ^ (r - (j : ℕ))

private theorem pathCovector_rec (r : ℕ) (t : ℝ) (j : Fin r) :
    (1 - t) * pathCovector r t j.castSucc + t * pathCovector r t j.succ = 0 := by
  have hj : r - (j : ℕ) = r - ((j : ℕ) + 1) + 1 := by omega
  simp only [pathCovector, Fin.val_castSucc, Fin.val_succ, hj, pow_succ]
  ring

private theorem pathCovector_sum_pos (r : ℕ) (t : ℝ) :
    0 < ∑ j, pathCovector r t j * pathCovector r t j := by
  refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ?_
  by_cases ht : t = 0
  · exact ⟨Fin.last r, Finset.mem_univ _, mul_self_pos.2 (by simp [pathCovector, ht])⟩
  · exact ⟨0, Finset.mem_univ _, mul_self_pos.2 (by simp [pathCovector, ht])⟩

/-- The linear path, extended from `ℝ^r` to `ℝ^(r+1)`. -/
private noncomputable def pathMap (r : ℕ) (t : ℝ) : (Fin (r + 1) → ℝ) →L[ℝ] Fin (r + 1) → ℝ :=
  (1 - t) • (ContinuousLinearMap.pi fun i => Fin.lastCases 0
      (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) j.castSucc) i) +
    t • (ContinuousLinearMap.pi fun i => Fin.cases 0
      (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) j.castSucc) i) +
    ContinuousLinearMap.smulRightL ℝ _ _
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) (Fin.last r))
      (pathCovector r t)

private theorem pathMap_apply (r : ℕ) (t : ℝ) (y : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    pathMap r t y i = (1 - t) * Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => y j.castSucc) i +
      t * Fin.cases (motive := fun _ => ℝ) 0 (fun j => y j.castSucc) i +
        y (Fin.last r) * pathCovector r t i := by
  have h1 : (Fin.lastCases 0
      (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) j.castSucc) i :
        (Fin (r + 1) → ℝ) →L[ℝ] ℝ) y =
      Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => y j.castSucc) i := by
    induction i using Fin.lastCases <;> simp
  have h2 : (Fin.cases 0
      (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => ℝ) j.castSucc) i :
        (Fin (r + 1) → ℝ) →L[ℝ] ℝ) y =
      Fin.cases (motive := fun _ => ℝ) 0 (fun j => y j.castSucc) i := by
    induction i using Fin.cases <;> simp
  simp [pathMap, h1, h2]

private theorem pathMap_injective (r : ℕ) (t : ℝ) : Function.Injective (pathMap r t) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  have hlast : y (Fin.last r) = 0 := by
    have h0 : ∑ i, pathCovector r t i * pathMap r t y i = 0 := by simp [hy]
    simp only [pathMap_apply, mul_add, Finset.sum_add_distrib] at h0
    rw [Fin.sum_univ_castSucc (n := r), Fin.sum_univ_succ (n := r)] at h0
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.cases_zero, Fin.cases_succ,
      mul_zero, add_zero, zero_add] at h0
    rw [← Finset.sum_add_distrib] at h0
    have hz : ∑ j : Fin r, (pathCovector r t j.castSucc * ((1 - t) * y j.castSucc) +
        pathCovector r t j.succ * (t * y j.castSucc)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        linear_combination y j.castSucc * pathCovector_rec r t j
    rw [hz, zero_add] at h0
    have h1 : y (Fin.last r) * ∑ i, pathCovector r t i * pathCovector r t i = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact (mul_eq_zero.1 h1).resolve_right (pathCovector_sum_pos r t).ne'
  have h2 : ∀ i, pathMap r t y i = 0 := fun i => by rw [hy]; rfl
  by_cases ht : t = 0
  · funext i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast j => simpa [pathMap_apply, ht, hlast] using h2 j.castSucc
  · suffices hv : ∀ k (j : Fin r), r ≤ (j : ℕ) + k → y j.castSucc = 0 by
      funext i
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast j => exact hv r j (Nat.le_add_left r _)
    intro k
    induction k with
    | zero => exact fun j hj => absurd hj (by simp)
    | succ k ih =>
      intro j hj
      have h := h2 j.succ
      rw [pathMap_apply, hlast, zero_mul, add_zero] at h
      rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨i, hi⟩ | hi
      · have hik : y i.castSucc = 0 := ih i (by
          have := congrArg Fin.val hi
          simp at this
          omega)
        have hl : Fin.lastCases (motive := fun _ => ℝ) 0 (fun a => y a.castSucc) j.succ = 0 := by
          rw [hi, Fin.lastCases_castSucc, hik]
        rw [hl] at h
        simpa [ht] using h
      · have hl : Fin.lastCases (motive := fun _ => ℝ) 0 (fun a => y a.castSucc) j.succ = 0 := by
          rw [hi, Fin.lastCases_last]
        rw [hl] at h
        simpa [ht] using h

private theorem contDiff_pathMap (r : ℕ) : ContDiff ℝ ∞ (pathMap r) := by
  refine (((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)).add
      ((ContinuousLinearMap.contDiff _).comp (contDiff_pi.2 fun j => ?_))
  unfold pathCovector
  fun_prop

private theorem exists_equiv_pathMap (r : ℕ) (t : ℝ) :
    ∃ e : (Fin (r + 1) → ℝ) ≃L[ℝ] Fin (r + 1) → ℝ,
      (e : (Fin (r + 1) → ℝ) →L[ℝ] Fin (r + 1) → ℝ) = pathMap r t :=
  ⟨(LinearEquiv.ofInjectiveEndo (pathMap r t).toLinearMap
    (pathMap_injective r t)).toContinuousLinearEquiv, rfl⟩

private theorem contDiff_inverse_pathMap (r : ℕ) :
    ContDiff ℝ ∞ fun t => (pathMap r t).inverse := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  obtain ⟨e, he⟩ := exists_equiv_pathMap r t
  have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at h
  exact h.comp t (contDiff_pathMap r).contDiffAt

private theorem extendZero_pathMap_add (t c : ℝ) {y : Fin (r + 1) → ℝ}
    (hy : y (Fin.last r) = 0) :
    extendZero (r + 1) (pathMap r t y + Pi.single 0 (t * c)) =
      shiftPath t c (extendZero (r + 1) y) := by
  funext i
  simp only [shiftPath]
  cases i with
  | zero =>
    simp only [extendZero, Nat.succ_pos, ↓reduceDIte, shiftInf, Pi.add_apply, pathMap_apply, hy]
    have e0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = 0 := rfl
    have hl : Fin.lastCases (motive := fun _ => ℝ) 0 (fun j => y j.castSucc) (0 : Fin (r + 1)) =
        y 0 := by
      rcases Fin.eq_castSucc_or_eq_last (0 : Fin (r + 1)) with ⟨j, hj⟩ | hj
      · rw [hj, Fin.lastCases_castSucc]
      · rw [hj, Fin.lastCases_last, hy]
    simp [e0, hl]
  | succ i =>
    simp only [shiftInf]
    by_cases h : i + 1 < r + 1
    · have hi : i < r := by omega
      have e : (⟨i + 1, h⟩ : Fin (r + 1)) = (⟨i, hi⟩ : Fin r).succ := rfl
      have e' : (⟨i, by omega⟩ : Fin (r + 1)) = (⟨i, hi⟩ : Fin r).castSucc := rfl
      simp only [extendZero, h, show i < r + 1 by omega, ↓reduceDIte, Pi.add_apply, pathMap_apply,
        hy, zero_mul, add_zero, e, e', Fin.cases_succ,
        Pi.single_eq_of_ne (Fin.succ_ne_zero (⟨i, hi⟩ : Fin r))]
      congr 1
      rcases Fin.eq_castSucc_or_eq_last (⟨i, hi⟩ : Fin r).succ with ⟨j, hj⟩ | hj
      · rw [hj, Fin.lastCases_castSucc]
      · rw [hj, Fin.lastCases_last, hy]
    · have hz : extendZero (r + 1) y i = 0 := by
        by_cases h' : i < r + 1
        · have e : (⟨i, h'⟩ : Fin (r + 1)) = Fin.last r :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          simp [extendZero, h', e, hy]
        · simp [extendZero, h']
      rw [hz]
      simp [extendZero, h]

/-- The time of the motion over the extended simplex: the smooth step of the affine function
with the values `w` at the vertices. -/
noncomputable def ExtSimplex.stepTime (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  Real.smoothTransition (ExtSimplex.affine w s)

/-- The time of the motion commutes with the maps of extended simplices. -/
theorem ExtSimplex.stepTime_map (f : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
    (s : ExtSimplex m) :
    ExtSimplex.stepTime w (ExtSimplex.map f s) = ExtSimplex.stepTime (w ∘ f) s := by
  rw [ExtSimplex.stepTime, ExtSimplex.stepTime, ExtSimplex.affine_map]

/-- With the value `0` at all vertices the time is `0`. -/
theorem ExtSimplex.stepTime_zero (s : ExtSimplex l) : ExtSimplex.stepTime (fun _ => 0) s = 0 := by
  rw [ExtSimplex.stepTime, ExtSimplex.affine_zero, Real.smoothTransition.zero]

/-- With the value `1` at all vertices the time is `1`. -/
theorem ExtSimplex.stepTime_one (s : ExtSimplex l) : ExtSimplex.stepTime (fun _ => 1) s = 1 := by
  rw [ExtSimplex.stepTime, ExtSimplex.affine_one, Real.smoothTransition.one]

/-- A subset of `ℝ^∞ × ℝ^d × |Δ^l|_e` moved along the path from the identity to the shift by
`c`, at the time over `s` given by the values `w` at the vertices. -/
def shiftSet (w : Fin (l + 1) → ℝ) (c : ℝ) (M : Set (TotalInf d l)) : Set (TotalInf d l) :=
  (fun x => (shiftPath (ExtSimplex.stepTime w x.2.2) c x.1, x.2)) '' M

/-- Moving commutes with pulling back along a map of extended simplices. -/
theorem preimage_map_shiftSet (f : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (M : Set (TotalInf d l)) :
    TotalInf.map f ⁻¹' shiftSet w c M = shiftSet (w ∘ f) c (TotalInf.map f ⁻¹' M) := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyx' : ((shiftPath (ExtSimplex.stepTime w y.2.2) c y.1, y.2) : TotalInf d l) =
        TotalInf.map f x := hyx
    have h2 : y.2 = (TotalInf.map f x).2 := (congrArg (fun z : TotalInf d l => z.2) hyx' :)
    refine ⟨(y.1, x.2), ?_, Prod.ext ?_ rfl⟩
    · show (y.1, (TotalInf.map f x).2) ∈ M
      rw [← h2]
      exact hy
    · have h1 : shiftPath (ExtSimplex.stepTime w y.2.2) c y.1 = x.1 :=
        (congrArg (fun z : TotalInf d l => z.1) hyx' :)
      show shiftPath (ExtSimplex.stepTime (w ∘ f) x.2.2) c y.1 = x.1
      rw [← ExtSimplex.stepTime_map, ← h1, h2]
      rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨TotalInf.map f y, hy, Prod.ext (by
      show shiftPath (ExtSimplex.stepTime w (ExtSimplex.map f y.2.2)) c y.1 = _
      rw [ExtSimplex.stepTime_map]; rfl) rfl⟩

/-- At time `0` nothing moves. -/
theorem shiftSet_zero (c : ℝ) (M : Set (TotalInf d l)) : shiftSet (fun _ => 0) c M = M := by
  simp [shiftSet, ExtSimplex.stepTime_zero, shiftPath_zero]

/-- At time `1` a set is shifted. -/
theorem shiftSet_one (c : ℝ) (M : Set (TotalInf d l)) :
    shiftSet (fun _ => 1) c M = (fun x => (shiftInf c x.1, x.2)) '' M := by
  simp [shiftSet, ExtSimplex.stepTime_one, shiftPath_one]

/-- A family moved along the path is again a family, embedded in one more dimension. -/
theorem PBordSimplex.exists_shiftSet (σ : PBordSimplex r n d k l) (w : Fin (l + 1) → ℝ) (c : ℝ) :
    ∃ τ : PBordSimplex (r + 1) n d k l,
      τ.I = σ.I ∧ Total.toInf '' τ.M = shiftSet w c (Total.toInf '' σ.M) := by
  let T : (Fin (l + 1) → ℝ) → ℝ := fun x => Real.smoothTransition (∑ i, x i * w i)
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const)
  have hTs : ∀ s : ExtSimplex l, T s.1 = ExtSimplex.stepTime w s := fun _ => rfl
  let b : ℝ → Fin (r + 1) → ℝ := fun t => Pi.single 0 (t * c)
  have hb : ContDiff ℝ ∞ b := contDiff_pi.2 fun j => by
    by_cases hj : j = 0
    · subst hj
      simpa [b] using contDiff_id.mul contDiff_const
    · simpa [b, Pi.single_eq_of_ne hj] using contDiff_const
  let φ : Ambient (r + 1) d l → Fin (r + 1) → ℝ :=
    fun e => (pathMap r (T e.2.2)).inverse (e.1 - b (T e.2.2))
  have hφ : ContDiff ℝ ∞ φ :=
    ((contDiff_inverse_pathMap r).comp (hT.comp (contDiff_snd.comp contDiff_snd))).clm_apply
      (contDiff_fst.sub (hb.comp (hT.comp (contDiff_snd.comp contDiff_snd))))
  have hs : ∀ x u, ∃ v, fderiv ℝ φ x (v, 0) = u := by
    intro x u
    obtain ⟨e, he⟩ := exists_equiv_pathMap r (T x.2.2)
    have h1 := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)).comp x.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x.1 x.2)
    have h2 : HasFDerivAt (φ ∘ fun v => (v, x.2)) (pathMap r (T x.2.2)).inverse x.1 := by
      have h := (pathMap r (T x.2.2)).inverse.hasFDerivAt.comp x.1
        ((hasFDerivAt_id x.1).sub_const (b (T x.2.2)))
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    refine ⟨pathMap r (T x.2.2) u, ?_⟩
    have h3 := congrArg (fun L => L (pathMap r (T x.2.2) u)) (h1.unique h2)
    simp only [← he, ContinuousLinearMap.inverse_equiv] at h3 ⊢
    simpa using h3
  have hset : Total.toInf '' (Total.fibreMap φ ⁻¹' σ.stabilize.M) =
      shiftSet w c (Total.toInf '' σ.M) := by
    rw [← σ.toInf_image_stabilize]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, he⟩ := exists_equiv_pathMap r (T x.2.2.1)
      refine ⟨_, ⟨_, hx, rfl⟩, Prod.ext ?_ rfl⟩
      show shiftPath (ExtSimplex.stepTime w x.2.2) c
        (extendZero (r + 1) (φ (Total.toAmbient x))) = _
      rw [← hTs, ← extendZero_pathMap_add _ _ (show φ x.toAmbient (Fin.last r) = 0 from hx.2)]
      show extendZero (r + 1) (pathMap r (T x.2.2.1)
        ((pathMap r (T x.2.2.1)).inverse (x.1 - b (T x.2.2.1))) + b (T x.2.2.1)) = _
      simp only [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
      rfl
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨e, he⟩ := exists_equiv_pathMap r (T y.2.2.1)
      refine ⟨(pathMap r (T y.2.2.1) y.1 + b (T y.2.2.1), y.2), ?_, Prod.ext ?_ rfl⟩
      · show ((pathMap r (T y.2.2.1)).inverse
            (pathMap r (T y.2.2.1) y.1 + b (T y.2.2.1) - b (T y.2.2.1)), y.2) ∈ σ.stabilize.M
        simp only [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
          add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
        exact hy
      · show extendZero (r + 1) (pathMap r (T y.2.2.1) y.1 + b (T y.2.2.1)) = _
        rw [extendZero_pathMap_add _ _ hy.2, hTs]
        rfl
  have hbd : Bornology.IsBounded (Prod.fst '' (Total.fibreMap φ ⁻¹' σ.stabilize.M)) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.stabilize.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨max C 0 + (max C 0 + |c|), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he⟩ := exists_equiv_pathMap r (T x.2.2.1)
    have hy : ∀ i, |extendZero (r + 1) (φ (Total.toAmbient x)) i| ≤ max C 0 := fun i => by
      unfold extendZero
      split_ifs
      · exact ((norm_le_pi_norm _ _).trans (hC _ ⟨_, hx, rfl⟩)).trans (le_max_left _ _)
      · simp
    have hx1 : extendZero (r + 1) x.1 =
        shiftPath (T x.2.2.1) c (extendZero (r + 1) (φ (Total.toAmbient x))) := by
      rw [← extendZero_pathMap_add _ _ (show φ (Total.toAmbient x) (Fin.last r) = 0 from hx.2)]
      show _ = extendZero (r + 1) (pathMap r (T x.2.2.1)
        ((pathMap r (T x.2.2.1)).inverse (x.1 - b (T x.2.2.1))) + b (T x.2.2.1))
      simp only [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hj : x.1 j = extendZero (r + 1) x.1 j := by simp [extendZero, j.2]
    have ht0 : 0 ≤ T x.2.2.1 := Real.smoothTransition.nonneg _
    have ht1 : T x.2.2.1 ≤ 1 := Real.smoothTransition.le_one _
    rw [Real.norm_eq_abs, hj, hx1, shiftPath]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
      exact (mul_le_mul (by linarith) (hy _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_mul, abs_of_nonneg ht0]
      refine (mul_le_mul ht1 ?_ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      cases (j : ℕ) with
      | zero => simp [shiftInf]
      | succ i => exact (hy i).trans (le_add_of_nonneg_right (abs_nonneg c))
  exact ⟨σ.stabilize.fibrePreimage φ hφ hs hbd, rfl, hset⟩

/-- Moved with two different constants, two disjoint families are disjoint; moved from the
start at time `1`, any two families are. -/
theorem disjoint_shiftSet {c c' : ℝ} (hc : c ≠ c') (w : Fin (l + 1) → ℝ)
    (M M' : Set (Total r d l))
    (h : Disjoint M M' ∨ ∀ s, ExtSimplex.stepTime w s ≠ 0) :
    Disjoint (shiftSet w c (Total.toInf '' M)) (shiftSet w c' (Total.toInf '' M')) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨_, ⟨y', hy', rfl⟩, heq⟩
  replace heq : ((shiftPath (ExtSimplex.stepTime w y'.2.2) c' (extendZero r y'.1), y'.2) :
      TotalInf d l) = (shiftPath (ExtSimplex.stepTime w y.2.2) c (extendZero r y.1), y.2) := heq
  have h2 : y'.2 = y.2 := congrArg (fun z : TotalInf d l => z.2) heq
  have h1 : shiftPath (ExtSimplex.stepTime w y'.2.2) c' (extendZero r y'.1) =
      shiftPath (ExtSimplex.stepTime w y.2.2) c (extendZero r y.1) :=
    congrArg (fun z : TotalInf d l => z.1) heq
  rw [h2] at h1
  by_cases ht : ExtSimplex.stepTime w y.2.2 = 0
  · rw [ht, shiftPath_zero, shiftPath_zero] at h1
    refine Set.disjoint_left.1 (h.resolve_right fun hn => hn _ ht) hy ?_
    rwa [← (Prod.ext (extendZero_injective r h1) h2 : y' = y)]
  · exact hc (shiftPath_injective ht h1).1.symm

end HigherBord
