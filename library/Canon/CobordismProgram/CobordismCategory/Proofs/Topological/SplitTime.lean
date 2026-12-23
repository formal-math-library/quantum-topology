import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism
import Canon.Bridge.Proofs.HigherBord.SmoothFamily.Submanifold

/-!
# The time as last factor

The topological cobordism category embeds its morphisms in `ℝ^N × ℝ`, with the time last, while
long manifolds lie in `ℝ^(N+1)` with the time as first coordinate.

## Main definitions

* `CobordismProgram.Topological.splitTime N`: the isomorphism `ℝ^(N+1) ≃ ℝ^N × ℝ`.
* `CobordismProgram.Topological.atTime t`: the inclusions of `ℝ^N` in `ℝ^(N+1)` at given times.
* `CobordismProgram.Topological.stretch a b`: the time stretched from `[0, 1]` to `[a, b]`.
-/

open Set TopCat Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Topological

/-- The isomorphism `ℝ^(N+1) ≃ ℝ^N × ℝ` that puts the first coordinate last. -/
def splitTime (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin N) × ℝ :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).trans ((Fin.consEquivL ℝ fun _ ↦ ℝ).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
      ((EuclideanSpace.equiv (Fin N) ℝ).symm.prodCongr (.refl ℝ ℝ))))

variable {N : ℕ}

/-- The time of a point of `ℝ^(N+1)` in `ℝ^∞`. -/
theorem time_finiteCoordinates (e : EuclideanSpace ℝ (Fin (N + 1))) :
    GMTW.time (finiteCoordinates (N + 1) e) = e 0 := by
  rw [GMTW.time, finiteCoordinates_apply, dif_pos N.succ_pos]
  rfl

/-- The time vectors of `ℝ^(N+1)` and `ℝ^∞`. -/
theorem finiteCoordinates_single_zero (c : ℝ) :
    finiteCoordinates (N + 1) (EuclideanSpace.single 0 c) = Finsupp.single 0 c := by
  ext i
  rw [finiteCoordinates_apply]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [Finsupp.single_eq_of_ne hi.ne']
    split_ifs with h
    · exact PiLp.single_eq_of_ne _ (Fin.ne_of_val_ne hi.ne') _
    · rfl

/-- The last factor is the time. -/
theorem splitTime_snd (e : EuclideanSpace ℝ (Fin (N + 1))) : (splitTime N e).2 = e 0 :=
  rfl

/-- The first factor has the other coordinates. -/
theorem splitTime_fst (e : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin N) :
    (splitTime N e).1 i = e i.succ :=
  rfl

/-- The two ways into `ℝ^∞` agree. -/
theorem ambient_splitTime (e : EuclideanSpace ℝ (Fin (N + 1))) :
    GMTW.ambient N (splitTime N e) = finiteCoordinates (N + 1) e := by
  refine Finsupp.ext fun i ↦ ?_
  have h : GMTW.ambient N (splitTime N e) = Finsupp.mapDomain Nat.succ
      (finiteCoordinates N (splitTime N e).1) + Finsupp.single 0 (splitTime N e).2 := rfl
  rw [h, Finsupp.add_apply]
  cases i with
  | zero =>
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.single_eq_same, zero_add,
      finiteCoordinates_apply, dif_pos N.succ_pos]
    rfl
  | succ i =>
    rw [Finsupp.mapDomain_apply Nat.succ_injective, Finsupp.single_eq_of_ne (by simp), add_zero,
      finiteCoordinates_apply, finiteCoordinates_apply]
    simp only [Nat.add_lt_add_iff_right]
    rfl

/-- The coordinates in `ℝ^∞` of a point with given time and other coordinates. -/
theorem finiteCoordinates_splitTime_symm (z : EuclideanSpace ℝ (Fin N) × ℝ) :
    finiteCoordinates (N + 1) ((splitTime N).symm z) = GMTW.ambient N z := by
  rw [← ambient_splitTime, ContinuousLinearEquiv.apply_symm_apply]

/-- The vector in the direction of time has vanishing other coordinates. -/
theorem splitTime_symm_zero (c : ℝ) :
    (splitTime N).symm (0, c) = EuclideanSpace.single 0 c := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ (by simp [splitTime_snd])
  ext i
  simp [splitTime_fst]

/-- Points with bounded coordinates are bounded. -/
theorem norm_le_of_forall_abs_le (N : ℕ) : ∃ c : ℝ, ∀ (e : EuclideanSpace ℝ (Fin N)) (C : ℝ),
    0 ≤ C → (∀ i, |e i| ≤ C) → ‖e‖ ≤ c * C := by
  let L : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm
  exact ⟨‖L‖, fun e C hC h ↦ L.le_opNorm_of_le (x := ⇑e) ((pi_norm_le_iff_of_nonneg hC).2 h)⟩

variable {T : Type} {t : T → ℝ}

/-- The point of `ℝ^(N+1)` with the time `t` and given other coordinates. -/
def atTime (t : T → ℝ) (q : EuclideanSpace ℝ (Fin N) × T) : EuclideanSpace ℝ (Fin (N + 1)) :=
  (splitTime N).symm (q.1, t q.2)

/-- Its time and other coordinates. -/
theorem splitTime_atTime (q : EuclideanSpace ℝ (Fin N) × T) :
    splitTime N (atTime t q) = (q.1, t q.2) :=
  (splitTime N).apply_symm_apply _

/-- Its time. -/
theorem atTime_zero (q : EuclideanSpace ℝ (Fin N) × T) : atTime t q 0 = t q.2 :=
  congrArg Prod.snd (splitTime_atTime q)

/-- The derivatives of the inclusions at given times. -/
theorem fibreDeriv_atTime (q : EuclideanSpace ℝ (Fin N) × T) (u : EuclideanSpace ℝ (Fin N)) :
    fibreDeriv (atTime t) q u = (splitTime N).symm (u, 0) := by
  have h : HasFDerivAt (fun e ↦ atTime t (e, q.2)) _ q.1 := (splitTime N).symm.hasFDerivAt.comp q.1
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (t q.2) q.1))
  exact DFunLike.congr_fun h.fderiv u

variable [TopologicalSpace T]

/-- The inclusions at continuous times are smooth along the fibres. -/
theorem isSmoothAlongFibres_atTime (ht : Continuous t) :
    IsSmoothAlongFibres (atTime (N := N) t) univ :=
  HigherBord.isSmoothAlongFibres_of_contDiff_prod (splitTime N).symm.contDiff ht

/-! ### Stretching the time -/

omit [TopologicalSpace T]

variable {a b : T → ℝ}

/-- The point of `ℝ^(N+1)` whose time is stretched from `[0, 1]` to `[a, b]`. -/
def stretch (a b : T → ℝ) (q : EuclideanSpace ℝ (Fin (N + 1)) × T) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (splitTime N).symm ((splitTime N q.1).1, a q.2 + (b q.2 - a q.2) * q.1 0)

/-- Its time and other coordinates. -/
theorem splitTime_stretch (q : EuclideanSpace ℝ (Fin (N + 1)) × T) :
    splitTime N (stretch a b q) = ((splitTime N q.1).1, a q.2 + (b q.2 - a q.2) * q.1 0) :=
  (splitTime N).apply_symm_apply _

/-- Its time. -/
theorem stretch_zero (q : EuclideanSpace ℝ (Fin (N + 1)) × T) :
    stretch a b q 0 = a q.2 + (b q.2 - a q.2) * q.1 0 :=
  congrArg Prod.snd (splitTime_stretch q)

/-- Translations in time are stretched. -/
theorem stretch_add_single (e : EuclideanSpace ℝ (Fin (N + 1))) (s : T) (x : ℝ) :
    stretch a b (e + EuclideanSpace.single 0 x, s) =
      stretch a b (e, s) + EuclideanSpace.single 0 ((b s - a s) * x) := by
  rw [← splitTime_symm_zero, ← splitTime_symm_zero, stretch, stretch, ← map_add]
  refine congrArg _ (Prod.ext (by simp) ?_)
  have h : (e + (splitTime N).symm (0, x)) 0 = e 0 + x := by
    rw [← splitTime_snd, map_add, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [h]
  simp only [Prod.snd_add]
  ring

/-- Times between `0` and `1` are stretched to times between `a` and `b`. -/
theorem stretch_zero_mem_Icc {q : EuclideanSpace ℝ (Fin (N + 1)) × T} (hab : a q.2 < b q.2)
    (hq : q.1 0 ∈ Icc (0 : ℝ) 1) : stretch a b q 0 ∈ Icc (a q.2) (b q.2) := by
  rw [stretch_zero]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_pos.2 hab).le hq.1),
    by nlinarith [hq.2, sub_pos.2 hab]⟩

/-- The points with times between `a` and `b` are stretched points. -/
theorem exists_stretch_eq {s : T} {e : EuclideanSpace ℝ (Fin (N + 1))} (hab : a s < b s)
    (he : e 0 ∈ Icc (a s) (b s)) : ∃ e', e' 0 ∈ Icc (0 : ℝ) 1 ∧ stretch a b (e', s) = e := by
  have h := sub_pos.2 hab
  have h₀ := (splitTime N).apply_symm_apply ((splitTime N e).1, (e 0 - a s) / (b s - a s))
  have h₁ : (splitTime N).symm ((splitTime N e).1, (e 0 - a s) / (b s - a s)) 0 =
    (e 0 - a s) / (b s - a s) := congrArg Prod.snd h₀
  refine ⟨(splitTime N).symm ((splitTime N e).1, (e 0 - a s) / (b s - a s)), ?_, ?_⟩
  · rw [h₁]
    exact ⟨div_nonneg (sub_nonneg.2 he.1) h.le, (div_le_one h).2 (by linarith [he.2])⟩
  · rw [stretch, ContinuousLinearEquiv.symm_apply_eq, h₀, h₁, mul_div_cancel₀ _ h.ne',
      add_sub_cancel]
    rfl

/-- The derivatives of the stretching. -/
theorem fibreDeriv_stretch (q : EuclideanSpace ℝ (Fin (N + 1)) × T)
    (u : EuclideanSpace ℝ (Fin (N + 1))) : fibreDeriv (stretch a b) q u =
      (splitTime N).symm ((splitTime N u).1, (b q.2 - a q.2) * u 0) := by
  let π : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp (splitTime N).toContinuousLinearMap
  have h₁ : HasFDerivAt (fun e ↦ (L e, a q.2 + (b q.2 - a q.2) * π e)) _ q.1 :=
    L.hasFDerivAt.prodMk ((π.hasFDerivAt.const_mul (b q.2 - a q.2)).const_add (a q.2))
  have h : HasFDerivAt (fun e ↦ stretch a b (e, q.2)) _ q.1 :=
    (splitTime N).symm.hasFDerivAt.comp q.1 h₁
  exact DFunLike.congr_fun h.fderiv u

/-- The stretchings to continuous intervals are smooth along the fibres. -/
theorem isSmoothAlongFibres_stretch [TopologicalSpace T] (ha : Continuous a) (hb : Continuous b) :
    IsSmoothAlongFibres (stretch (N := N) a b) univ := by
  let π : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine HigherBord.isSmoothAlongFibres_of_contDiff_prod (V := ℝ × ℝ)
    (g := fun q ↦ (splitTime N).symm ((splitTime N q.1).1, q.2.1 + (q.2.2 - q.2.1) * π q.1))
    (φ := fun s ↦ (a s, b s)) ?_ (ha.prodMk hb)
  exact (splitTime N).symm.contDiff.comp
    ((contDiff_fst.comp ((splitTime N).contDiff.comp contDiff_fst)).prodMk
      (contDiff_snd.fst.add ((contDiff_snd.snd.sub contDiff_snd.fst).mul
        (π.contDiff.comp contDiff_fst))))

end CobordismProgram.Topological
