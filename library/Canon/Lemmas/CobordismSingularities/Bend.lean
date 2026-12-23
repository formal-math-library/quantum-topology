import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.CobordismSingularities.ConeCurve

/-!
# Bending a cylinder along the curve of a cone

Let `σ` be a family of bordisms over a point in `ℝ^r × ℝ^d` that is a cylinder in a box direction
`p`: the coordinates before `p` are `1/2` on it and it is invariant under translations in the
direction `p`.  Bending it along the curve of a cone gives the double of a cone: a new first
coordinate `v` of `ℝ^(r+1)` and the time `t_p` run through the two branches
`(± coneRadial s, 1/2 + coneRise s)`, `s ≥ 0`, over a slice of `σ`.

## Main definitions

* `CobordismSingularities.IsBendable.bend`: the bent family.

## Main results

* `CobordismSingularities.IsBendable.mem_verticalSpace`: its vertical tangent vectors on each
  branch.
-/

open scoped ContDiff Topology

namespace CobordismSingularities

open HigherBord

variable {r d : ℕ}

/-- Setting the coordinate `p` of a vector to zero, as a linear map. -/
noncomputable def eraseCoord (p : Fin d) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => if i = p then 0 else ContinuousLinearMap.proj i

/-- The coordinates of the erased vector. -/
theorem eraseCoord_apply (p : Fin d) (t : Fin d → ℝ) :
    eraseCoord p t = Function.update t p 0 := by
  funext i
  by_cases h : i = p
  · subst h
    simp [eraseCoord]
  · simp [eraseCoord, h]

/-- The point of the slice under a point of the bent family: the first coordinate of `ℝ^(r+1)` is
forgotten and the time in the direction `p` is set to `c`. -/
def bendSlicePoint (p : Fin d) (c : ℝ) (x : Total (r + 1) d 0) : Total r d 0 :=
  (fun i => x.1 i.succ, Function.update x.2.1 p c, x.2.2)

/-- The linear part of `bendSlicePoint` on the ambient spaces. -/
noncomputable def bendSliceLinear (r : ℕ) (p : Fin d) : Ambient (r + 1) d 0 →L[ℝ] Ambient r d 0 :=
  (Pi.compRightL ℝ (fun _ => ℝ) Fin.succ).prodMap
    ((eraseCoord p).prodMap (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)))

/-- `bendSlicePoint` on the ambient spaces, an affine map. -/
noncomputable def bendSliceMap (r : ℕ) (p : Fin d) (c : ℝ) (e : Ambient (r + 1) d 0) :
    Ambient r d 0 :=
  bendSliceLinear r p e + (0, Pi.single p c, 0)

/-- The value of the linear part. -/
theorem bendSliceLinear_apply (p : Fin d) (e : Ambient (r + 1) d 0) :
    bendSliceLinear r p e = (fun i => e.1 i.succ, Function.update e.2.1 p 0, e.2.2) :=
  Prod.ext rfl (Prod.ext (eraseCoord_apply p e.2.1) rfl)

/-- The value of the affine map. -/
theorem bendSliceMap_apply (p : Fin d) (c : ℝ) (e : Ambient (r + 1) d 0) :
    bendSliceMap r p c e = (fun i => e.1 i.succ, Function.update e.2.1 p c, e.2.2) := by
  rw [bendSliceMap, bendSliceLinear_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · funext i
    by_cases h : i = p
    · subst h
      simp
    · simp [h]
  · simp

/-- The branch of the double on which `± v` is not negative, cut out by a smooth equation: with
`u = ± v + t_p - 1/2` it is `coneRise u = t_p - 1/2`. -/
noncomputable def branchEquation (p : Fin d) (ε : ℝ) (e : Ambient (r + 1) d 0) : ℝ :=
  coneRise (ε * e.1 0 + e.2.1 p - 1 / 2) - (e.2.1 p - 1 / 2)

/-- The equation of a branch is smooth. -/
theorem contDiff_branchEquation (p : Fin d) (ε : ℝ) :
    ContDiff ℝ ∞ (branchEquation (r := r) p ε) := by
  unfold branchEquation
  have h1 : ContDiff ℝ ∞ fun e : Ambient (r + 1) d 0 => e.2.1 p :=
    (contDiff_apply ℝ ℝ p).comp (contDiff_fst.comp contDiff_snd)
  have h0 : ContDiff ℝ ∞ fun e : Ambient (r + 1) d 0 => e.1 0 :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_fst
  exact (contDiff_coneRise.comp (((contDiff_const.mul h0).add h1).sub contDiff_const)).sub
    (h1.sub contDiff_const)

/-- The derivative of the equation of a branch. -/
theorem fderiv_branchEquation (p : Fin d) (ε : ℝ) (x e : Ambient (r + 1) d 0) :
    fderiv ℝ (branchEquation p ε) x e =
      deriv coneRise (ε * x.1 0 + x.2.1 p - 1 / 2) * (ε * e.1 0 + e.2.1 p) - e.2.1 p := by
  let φ : Ambient (r + 1) d 0 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj p).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let ψ : Ambient (r + 1) d 0 →L[ℝ] ℝ :=
    ε • (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  have hu : HasFDerivAt (fun e : Ambient (r + 1) d 0 => ε * e.1 0 + e.2.1 p - 1 / 2)
      (ψ + φ) x := (ψ.hasFDerivAt.add φ.hasFDerivAt).sub_const _
  have h : HasFDerivAt (branchEquation p ε)
      (deriv coneRise (ε * x.1 0 + x.2.1 p - 1 / 2) • (ψ + φ) - φ) x :=
    (((contDiff_coneRise.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hu).sub
      (φ.hasFDerivAt.sub_const _)
  rw [h.fderiv]
  simp [φ, ψ]
  ring

section Family

variable {m : ℕ} {k k' : Fin d → ℕ} (σ : PBordSimplex r m d k 0) (p : Fin d) (c : ℝ)

/-- The manifold of the bent family. -/
def bentSet : Set (Total (r + 1) d 0) :=
  {x | bendSlicePoint p c x ∈ σ.M ∧ x.2.1 p ∈ Set.Ioo 0 1 ∧
    coneRise (|x.1 0| + x.2.1 p - 1 / 2) = x.2.1 p - 1 / 2}

/-- On the bent family the parameter of the curve is not negative, and the size of the new
coordinate is the radial coordinate of the curve. -/
theorem bentSet_param {x : Total (r + 1) d 0} (hx : x ∈ bentSet σ p c) :
    0 ≤ |x.1 0| + x.2.1 p - 1 / 2 ∧ coneRadial (|x.1 0| + x.2.1 p - 1 / 2) = |x.1 0| := by
  have h : coneRadial (|x.1 0| + x.2.1 p - 1 / 2) = |x.1 0| := by
    rw [coneRadial, hx.2.2]
    ring
  exact ⟨coneRadial_nonneg_iff.1 (by rw [h]; exact abs_nonneg _), h⟩

/-- Near each of its points the bent family is one branch: on the open set `-1/2 < ± v` it is
cut out by the slice and the equation of the branch. -/
theorem mem_bentSet_iff {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {x : Total (r + 1) d 0}
    (hx : -(1 / 2) < ε * x.1 0) :
    x ∈ bentSet σ p c ↔ bendSlicePoint p c x ∈ σ.M ∧ x.2.1 p ∈ Set.Ioo 0 1 ∧
      branchEquation p ε x.toAmbient = 0 := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  show _ ↔ coneRise (ε * x.1 0 + x.2.1 p - 1 / 2) - (x.2.1 p - 1 / 2) = 0
  rw [sub_eq_zero]
  have habs : |ε * x.1 0| = |x.1 0| := by rcases hε with rfl | rfl <;> simp
  rcases le_or_gt 0 (ε * x.1 0) with h0 | h0
  · rw [← habs, abs_of_nonneg h0]
  · rw [← habs, abs_of_neg h0]
    constructor
    · intro h
      have hu : coneRadial (-(ε * x.1 0) + x.2.1 p - 1 / 2) = -(ε * x.1 0) := by
        rw [coneRadial, h]
        ring
      have hu1 := lt_one_of_coneRadial_lt_one (show coneRadial _ < 1 by rw [hu]; linarith)
      have hu0 := coneRadial_nonneg_iff.1 (show 0 ≤ coneRadial _ by rw [hu]; linarith)
      rw [coneRise_eq_zero (abs_le.2 ⟨by linarith, hu1.le⟩)] at h
      rw [coneRise_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact h
    · intro h
      have hu : coneRadial (-(ε * x.1 0 + x.2.1 p - 1 / 2)) = -(ε * x.1 0) := by
        rw [coneRadial_neg, coneRadial, h]
        ring
      have hu1 := lt_one_of_coneRadial_lt_one (show coneRadial _ < 1 by rw [hu]; linarith)
      have hu0 := coneRadial_nonneg_iff.1 (show 0 ≤ coneRadial _ by rw [hu]; linarith)
      rw [coneRise_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩)] at h
      rw [coneRise_eq_zero (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact h

/-- Every point lies in the open set of one of the two branches. -/
theorem exists_branch (v : ℝ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * v := by
  rcases le_total 0 v with h | h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

/-- The conditions under which a cylinder can be bent into a family with intervals `J`: the
coordinates before `p` are `1/2` on it; `c` is in the box and in an interval of the direction
`p`; the intervals of `J` avoid `1/2` before `p`, avoid `(1/4, 3/4)` in the direction `p`, where
they span `(0, 1)`, and lie in those of the cylinder after `p`; and the boxes agree off `p`. -/
def IsBendable (J : ∀ i, IntSimplex (k' i) 0) : Prop :=
  (∀ x ∈ σ.M, ∀ i, i < p → x.2.1 i = 1 / 2) ∧
  (∀ s, ∃ j, (σ.I p).a j s ≤ c ∧ c ≤ (σ.I p).b j s) ∧
  (∀ s, (σ.I p).a 0 s < c ∧ c < (σ.I p).b (Fin.last (k p)) s) ∧
  (∀ i, i < p → ∀ j s, ¬((J i).a j s ≤ 1 / 2 ∧ 1 / 2 ≤ (J i).b j s)) ∧
  (∀ j s, (J p).b j s ≤ 1 / 4 ∨ 3 / 4 ≤ (J p).a j s) ∧
  (∀ s, (J p).a 0 s = 0 ∧ (J p).b (Fin.last (k' p)) s = 1) ∧
  (∀ i, p < i → ∀ j s, ∃ j', (σ.I i).a j' s ≤ (J i).a j s ∧ (J i).b j s ≤ (σ.I i).b j' s) ∧
  ∀ i, i ≠ p → ∀ s, (J i).a 0 s = (σ.I i).a 0 s ∧
    (J i).b (Fin.last (k' i)) s = (σ.I i).b (Fin.last (k i)) s

variable {σ p c} {J : ∀ i, IntSimplex (k' i) 0}

/-- The coordinates before `p` are `1/2`. -/
theorem IsBendable.half (h : IsBendable σ p c J) : ∀ x ∈ σ.M, ∀ i, i < p → x.2.1 i = 1 / 2 :=
  h.1

/-- The slice lies over an interval. -/
theorem IsBendable.mem_cut (h : IsBendable σ p c J) : ∀ s, ∃ j,
    (σ.I p).a j s ≤ c ∧ c ≤ (σ.I p).b j s :=
  h.2.1

/-- The slice lies in the box. -/
theorem IsBendable.mem_box (h : IsBendable σ p c J) :
    ∀ s, (σ.I p).a 0 s < c ∧ c < (σ.I p).b (Fin.last (k p)) s :=
  h.2.2.1

/-- The new intervals before `p` avoid `1/2`. -/
theorem IsBendable.avoid (h : IsBendable σ p c J) :
    ∀ i, i < p → ∀ j s, ¬((J i).a j s ≤ 1 / 2 ∧ 1 / 2 ≤ (J i).b j s) :=
  h.2.2.2.1

/-- The new intervals in the direction `p` avoid the middle. -/
theorem IsBendable.outer (h : IsBendable σ p c J) :
    ∀ j s, (J p).b j s ≤ 1 / 4 ∨ 3 / 4 ≤ (J p).a j s :=
  h.2.2.2.2.1

/-- The box in the direction `p` is `(0, 1)`. -/
theorem IsBendable.span (h : IsBendable σ p c J) :
    ∀ s, (J p).a 0 s = 0 ∧ (J p).b (Fin.last (k' p)) s = 1 :=
  h.2.2.2.2.2.1

/-- After `p` the new intervals lie in old ones. -/
theorem IsBendable.refines (h : IsBendable σ p c J) :
    ∀ i, p < i → ∀ j s, ∃ j', (σ.I i).a j' s ≤ (J i).a j s ∧ (J i).b j s ≤ (σ.I i).b j' s :=
  h.2.2.2.2.2.2.1

/-- Off `p` the boxes agree. -/
theorem IsBendable.same_box (h : IsBendable σ p c J) :
    ∀ i, i ≠ p → ∀ s, (J i).a 0 s = (σ.I i).a 0 s ∧
      (J i).b (Fin.last (k' i)) s = (σ.I i).b (Fin.last (k i)) s :=
  h.2.2.2.2.2.2.2

/-- The bent family lies over the new boxes. -/
theorem IsBendable.subset_box (h : IsBendable σ p c J) {x : Total (r + 1) d 0}
    (hx : x ∈ bentSet σ p c) : x.2 ∈ boxFamily J := by
  intro i
  by_cases hi : i = p
  · subst hi
    rw [(h.span _).1, (h.span _).2]
    exact hx.2.1
  · have hb := σ.subset_box _ hx.1 i
    rw [(h.same_box i hi _).1, (h.same_box i hi _).2]
    simpa [bendSlicePoint, Function.update_of_ne hi] using hb

/-- The bent family is bounded in the direction of `ℝ^(r+1)`. -/
theorem isBounded_bentSet : Bornology.IsBounded (Prod.fst '' bentSet σ p c) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max C (5 / 4), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (by norm_num))).2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Real.norm_eq_abs, ← (bentSet_param σ p c hx).2]
    exact ((le_abs_self _).trans (abs_coneRadial_le _)).trans (le_max_right _ _)
  · exact ((norm_le_pi_norm (bendSlicePoint p c x).1 i).trans (hC _ ⟨_, hx.1, rfl⟩)).trans
      (le_max_left _ _)

/-- The bent family is closed over the new boxes. -/
theorem IsBendable.mem_of_mem_closure (h : IsBendable σ p c J) {x : Total (r + 1) d 0}
    (hx : x ∈ closure (bentSet σ p c)) (hbox : x.2 ∈ boxFamily J) : x ∈ bentSet σ p c := by
  have hcont : Continuous (bendSlicePoint (r := r) p c) := by
    unfold bendSlicePoint
    exact (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_snd).update p continuous_const).prodMk
        (continuous_snd.comp continuous_snd))
  have hp : x.2.1 p ∈ Set.Ioo 0 1 := by
    have hb := hbox p
    rw [(h.span _).1, (h.span _).2] at hb
    exact hb
  refine ⟨σ.isClosed _ (hcont.closure_preimage_subset σ.M (closure_mono (fun y hy => hy.1) hx))
    fun i => ?_, hp, ?_⟩
  · by_cases hi : i = p
    · subst hi
      simpa [bendSlicePoint] using h.mem_box _
    · have hb := hbox i
      rw [(h.same_box i hi _).1, (h.same_box i hi _).2] at hb
      simpa [bendSlicePoint, Function.update_of_ne hi] using hb
  · have hc : Continuous fun y : Total (r + 1) d 0 => |y.1 0| + y.2.1 p - 1 / 2 := by
      unfold HigherBord.Total
      fun_prop
    exact closure_minimal (fun y hy => hy.2.2)
      (isClosed_eq (contDiff_coneRise.continuous.comp hc) (by unfold HigherBord.Total; fun_prop)) hx

/-- At a point of the bent family, the slice gives a local equation and a tangent vector of unit
speed in the direction `p`. -/
theorem IsBendable.exists_equation (h : IsBendable σ p c J) {x : Total (r + 1) d 0}
    (hx : x ∈ bentSet σ p c) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hxε : -(1 / 2) < ε * x.1 0) :
    ∃ (q : ℕ) (F : Ambient r d 0 → Fin q → ℝ),
      q + (m + 0) = Module.finrank ℝ (Ambient r d 0) ∧
      IsLocalEquation (Total.toAmbient '' σ.M) (bendSlicePoint p c x).toAmbient F ∧
      (∃ l : Ambient r d 0, fderiv ℝ F (bendSlicePoint p c x).toAmbient l = 0 ∧ l.2.1 p = 1 ∧
        (∀ i, p < i → l.2.1 i = 0) ∧ l.2.2 = 0) ∧
      IsLocalEquation (Total.toAmbient '' bentSet σ p c) x.toAmbient
        (fun e => (Fin.cons (branchEquation p ε e) (F (bendSliceMap r p c e)) : Fin (q + 1) → ℝ)) ∧
      ∀ e, fderiv ℝ (fun e => (Fin.cons (branchEquation p ε e) (F (bendSliceMap r p c e)) :
          Fin (q + 1) → ℝ)) x.toAmbient e = 0 ↔
        fderiv ℝ (branchEquation p ε) x.toAmbient e = 0 ∧
          fderiv ℝ F (bendSlicePoint p c x).toAmbient (bendSliceLinear r p e) = 0 := by
  obtain ⟨j, hj⟩ := h.mem_cut (bendSlicePoint p c x).2.2
  obtain ⟨-, q, F, hq, hF, -, hT⟩ := σ.cut_submersive p j (bendSlicePoint p c x) hx.1
    (by simpa [bendSlicePoint] using hj.1) (by simpa [bendSlicePoint] using hj.2)
  obtain ⟨l, hl, hpl⟩ := hT (Pi.single ⟨p, le_rfl⟩ 1, 0)
    ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  have hl1 : ∀ i (hi : p ≤ i), l.2.1 i =
      (Pi.single (M := fun _ : {j : Fin d // p ≤ j} => ℝ) ⟨p, le_rfl⟩ 1) ⟨i, hi⟩ := fun i hi =>
    congrFun (congrArg Prod.fst hpl) ⟨i, hi⟩
  have hlp : l.2.1 p = 1 := by simpa using hl1 p le_rfl
  have hlgt : ∀ i, p < i → l.2.1 i = 0 := fun i hi => by
    rw [hl1 i hi.le, Pi.single_eq_of_ne]
    exact fun he => hi.ne' (congrArg Subtype.val he)
  have hls : l.2.2 = 0 := congrArg Prod.snd hpl
  refine ⟨q, F, hq, hF, ⟨l, hl, hlp, hlgt, hls⟩, ?_⟩
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := hF
  have hP : ∀ y : Total (r + 1) d 0, bendSliceMap r p c y.toAmbient =
    (bendSlicePoint p c y).toAmbient :=
    fun y => bendSliceMap_apply p c _
  have hPd : HasFDerivAt (bendSliceMap r p c) (bendSliceLinear r p) x.toAmbient :=
    (bendSliceLinear r p).hasFDerivAt.add_const _
  have hd : HasFDerivAt
      (fun e => (Fin.cons (branchEquation p ε e) (F (bendSliceMap r p c e)) : Fin (q + 1) → ℝ))
      ((fderiv ℝ (branchEquation p ε) x.toAmbient).finCons
        ((fderiv ℝ F (bendSlicePoint p c x).toAmbient).comp (bendSliceLinear r p)))
          x.toAmbient := by
    refine HasFDerivAt.finCons
      ((contDiff_branchEquation p ε).differentiable (by simp) _).hasFDerivAt ?_
    rw [← hP x]
    exact ((hFs.differentiable (by simp) _).hasFDerivAt).comp _ hPd
  have hker : ∀ e, fderiv ℝ (fun e => (Fin.cons (branchEquation p ε e) (F (bendSliceMap r p c e)) :
          Fin (q + 1) → ℝ)) x.toAmbient e = 0 ↔
        fderiv ℝ (branchEquation p ε) x.toAmbient e = 0 ∧
          fderiv ℝ F (bendSlicePoint p c x).toAmbient (bendSliceLinear r p e) = 0 := by
    intro e
    rw [hd.fderiv]
    constructor
    · intro h0
      exact ⟨by simpa using congrFun h0 0, funext fun i => by simpa using congrFun h0 i.succ⟩
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h1
      · simpa using congrFun h2 i
  refine ⟨⟨?_, ?_, bendSliceMap r p c ⁻¹' U ∩ ({e | -(1 / 2) < ε * e.1 0} ∩
      {e | e.2.1 p ∈ Set.Ioo 0 1}), ?_, ⟨by simpa [hP] using hxU, hxε, hx.2.1⟩, ?_⟩, hker⟩
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using contDiff_branchEquation p ε
    · simp only [Fin.cons_succ]
      exact (contDiff_pi.1 (hFs.comp
        (((bendSliceLinear r p).contDiff).add contDiff_const))) i
  · rw [hd.fderiv]
    intro y
    obtain ⟨e₁, he₁⟩ := hsurj (Fin.tail y)
    let e₂ : Ambient r d 0 := e₁ - (e₁.2.1 p) • l
    have he₂ : fderiv ℝ F (bendSlicePoint p c x).toAmbient e₂ = Fin.tail y := by
      simp [e₂, he₁, hl]
    let e₃ : Ambient (r + 1) d 0 := (Fin.cons 0 e₂.1, e₂.2)
    have he₃ : bendSliceLinear r p e₃ = e₂ := by
      rw [bendSliceLinear_apply]
      refine Prod.ext (funext fun i => by simp [e₃]) (Prod.ext ?_ rfl)
      exact Function.update_eq_self_iff.2 (by simp [e₃, e₂, hlp])
    let w : Ambient (r + 1) d 0 := (Pi.single 0 ε, Pi.single p (-1), 0)
    have hw : bendSliceLinear r p w = 0 := by
      rw [bendSliceLinear_apply]
      refine Prod.ext (funext fun i => by simp [w, Fin.succ_ne_zero]) (Prod.ext ?_ rfl)
      funext i
      by_cases hi : i = p <;> simp [w, hi]
    have hw1 : fderiv ℝ (branchEquation p ε) x.toAmbient w = 1 := by
      rw [fderiv_branchEquation]
      rcases hε with rfl | rfl <;> simp [w]
    refine ⟨e₃ + (y 0 - fderiv ℝ (branchEquation p ε) x.toAmbient e₃) • w, ?_⟩
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hw1]
    · simp [hw, he₃, he₂, Fin.tail]
  · refine (hU.preimage ((bendSliceLinear r p).continuous.add continuous_const)).inter
      ((isOpen_lt continuous_const ?_).inter (isOpen_Ioo.preimage ?_))
    · fun_prop
    · fun_prop
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyU, hyε, hyp⟩
      refine ⟨?_, hyU, hyε, hyp⟩
      obtain ⟨hy1, -, hy3⟩ := (mem_bentSet_iff σ p c hε hyε).1 hy
      have hFy : F (bendSliceMap r p c y.toAmbient) = 0 :=
        ((Set.ext_iff.1 hMU _).1 ⟨⟨_, hy1, (hP y).symm⟩, hyU⟩).1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hy3
      · simpa using congrFun hFy i
    · rintro ⟨hFe, heU, heε, hep⟩
      refine ⟨?_, heU, heε, hep⟩
      have h0 : branchEquation p ε e = 0 := by simpa using congrFun hFe 0
      have h1 : F (bendSliceMap r p c e) = 0 := funext fun i => by
        simpa using congrFun hFe i.succ
      obtain ⟨⟨z, hz, hze⟩, -⟩ := (Set.ext_iff.1 hMU _).2 ⟨h1, heU⟩
      rw [bendSliceMap_apply] at hze
      have hs : z.2.2.1 = e.2.2 := congrArg (fun a => a.2.2) hze
      refine ⟨(e.1, e.2.1, z.2.2), (mem_bentSet_iff σ p c hε heε).2 ⟨?_, hep, ?_⟩,
        Prod.ext rfl (Prod.ext rfl hs)⟩
      · have : bendSlicePoint p c (e.1, e.2.1, z.2.2) = z :=
          Total.toAmbient_injective (Prod.ext (congrArg Prod.fst hze).symm
            (Prod.ext (congrArg (fun a => a.2.1) hze).symm rfl))
        rw [this]
        exact hz
      · rw [show Total.toAmbient (e.1, e.2.1, z.2.2) = e from Prod.ext rfl (Prod.ext rfl hs)]
        exact h0

/-- The lift of a tangent vector of the slice and a speed of the parameter of the curve to a
tangent vector of a branch. -/
noncomputable def branchLift (p : Fin d) (ε b : ℝ) (e : Ambient r d 0) (w : ℝ) :
    Ambient (r + 1) d 0 :=
  (Fin.cons (ε * (w - b * w)) e.1, Function.update e.2.1 p (b * w), e.2.2)

/-- At a point of a branch the projection to the simplex is submersive, and so are the
projections of the cuts. -/
theorem IsBendable.submersive (h : IsBendable σ p c J) {x : Total (r + 1) d 0}
    (hx : x ∈ bentSet σ p c) :
    IsSubmersiveOnAt (m + 0) (Total.toAmbient '' bentSet σ p c) (simplexProj (r + 1) d 0)
        (simplexDirection 0) x.toAmbient ∧
      ∀ i j, (J i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (J i).b j x.2.2 →
        IsSubmersiveOnAt (m + 0) (Total.toAmbient '' bentSet σ p c) (cutProj (r + 1) d 0 i)
          (Submodule.prod ⊤ (simplexDirection 0)) x.toAmbient := by
  obtain ⟨ε, hε, hεx⟩ := exists_branch (x.1 0)
  obtain ⟨q, F, hq, hF, ⟨l, hl, hlp, hlgt, hls⟩, hG, hker⟩ :=
    h.exists_equation hx hε (show -(1 / 2) < ε * x.1 0 by linarith)
  have hdim : q + 1 + (m + 0) = Module.finrank ℝ (Ambient (r + 1) d 0) := by
    rw [finrank_ambient] at hq ⊢
    omega
  have hmem : x.toAmbient ∈ Total.toAmbient '' bentSet σ p c := ⟨x, hx, rfl⟩
  have hPmem : (bendSlicePoint p c x).toAmbient ∈ Total.toAmbient '' σ.M := ⟨_, hx.1, rfl⟩
  -- the tangent vectors of the slice are killed by the equation of the slice, whichever it is
  have hsimp : ∀ e, fderiv ℝ (fun e => (Fin.cons (branchEquation p ε e)
      (F (bendSliceMap r p c e)) : Fin (q + 1) → ℝ)) x.toAmbient e = 0 →
        e.2.2 ∈ simplexDirection 0 := by
    intro e he
    obtain ⟨-, q', F', -, hF', hmaps, -⟩ := σ.submersion _ hx.1
    have he' : bendSliceLinear r p e ∈ LinearMap.ker
        (fderiv ℝ F (bendSlicePoint p c x).toAmbient : Ambient r d 0 →ₗ[ℝ] Fin q → ℝ) :=
      LinearMap.mem_ker.2 ((hker e).1 he).2
    rw [← tangentSpace_eq_ker hF hPmem, tangentSpace_eq_ker hF' hPmem] at he'
    have := hmaps _ he'
    simpa [simplexProj, bendSliceLinear_apply] using this
  refine ⟨⟨hmem, q + 1, _, hdim, hG, hsimp, fun w hw => ⟨0, map_zero _, ?_⟩⟩, ?_⟩
  · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  intro i j hi1 hi2
  refine ⟨hmem, q + 1, _, hdim, hG, fun e he => ⟨trivial, hsimp e he⟩, fun w hw => ?_⟩
  -- a tangent vector of the cylinder over the wanted coordinates
  have hw0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
  let u := ε * x.1 0 + x.2.1 p - 1 / 2
  have hu : coneRise u = x.2.1 p - 1 / 2 :=
    sub_eq_zero.1 ((mem_bentSet_iff σ p c hε (by linarith)).1 hx).2.2
  -- the direction `i` does not come before `p`
  have hip : p ≤ i := by
    by_contra hlt
    rw [not_le] at hlt
    have hhalf := h.half _ hx.1 i hlt
    simp only [bendSlicePoint, Function.update_of_ne hlt.ne] at hhalf
    rw [hhalf] at hi1 hi2
    exact h.avoid i hlt j _ ⟨hi1, hi2⟩
  obtain ⟨e₁, he₁, he₁p, he₁t, he₁s⟩ : ∃ e₁ : Ambient r d 0,
      fderiv ℝ F (bendSlicePoint p c x).toAmbient e₁ = 0 ∧ e₁.2.1 p = 0 ∧
      (∀ t (ht : i ≤ t), t ≠ p → e₁.2.1 t = w.1 ⟨t, ht⟩) ∧ e₁.2.2 = 0 := by
    have hcut : ∃ i₁ : Fin d, i₁ = i ∧ ∃ j₁, (σ.I i₁).a j₁ (bendSlicePoint p c x).2.2 ≤
        (bendSlicePoint p c x).2.1 i₁ ∧ (bendSlicePoint p c x).2.1 i₁ ≤
          (σ.I i₁).b j₁ (bendSlicePoint p c x).2.2 := by
      refine ⟨i, rfl, ?_⟩
      rcases hip.eq_or_lt with rfl | hlt
      · simpa [bendSlicePoint] using h.mem_cut _
      · obtain ⟨j', h1, h2⟩ := h.refines i hlt j x.2.2
        refine ⟨j', ?_, ?_⟩ <;>
          simp only [bendSlicePoint, Function.update_of_ne hlt.ne'] <;> linarith
    obtain ⟨i₁, rfl, j₁, hj₁, hj₂⟩ := hcut
    obtain ⟨-, q', F', -, hF', -, hT'⟩ := σ.cut_submersive i₁ j₁ _ hx.1 hj₁ hj₂
    obtain ⟨e, he, hpe⟩ := hT' (fun t => if t.1 = p then 0 else w.1 t, 0)
      ⟨Submodule.mem_top, Submodule.zero_mem _⟩
    have he' : e ∈ LinearMap.ker
        (fderiv ℝ F' (bendSlicePoint p c x).toAmbient : Ambient r d 0 →ₗ[ℝ] Fin q' → ℝ) :=
      LinearMap.mem_ker.2 he
    rw [← tangentSpace_eq_ker hF' hPmem, tangentSpace_eq_ker hF hPmem] at he'
    refine ⟨e - e.2.1 p • l, ?_, ?_, fun t ht htp => ?_, ?_⟩
    · have he'' : fderiv ℝ F (bendSlicePoint p c x).toAmbient e = 0 := LinearMap.mem_ker.1 he'
      simp [he'', hl]
    · simp [hlp]
    · have h1 : e.2.1 t = w.1 ⟨t, ht⟩ := by
        have := congrFun (congrArg Prod.fst hpe) ⟨t, ht⟩
        simpa [cutProj, htp] using this
      have h2 : l.2.1 t = 0 := hlgt t (lt_of_le_of_ne (hip.trans ht) (Ne.symm htp))
      simp [h1, h2]
    · have h1 : e.2.2 = 0 := congrArg Prod.snd hpe
      simp [h1, hls]
  -- the speed of the parameter
  obtain ⟨v, hv⟩ : ∃ v : ℝ, ∀ hp : i ≤ p, deriv coneRise u * v = w.1 ⟨p, hp⟩ := by
    by_cases hp : i ≤ p
    · have hi : i = p := le_antisymm hp hip
      subst hi
      refine ⟨w.1 ⟨i, le_rfl⟩ / deriv coneRise u, fun _ => mul_div_cancel₀ _ ?_⟩
      refine (deriv_coneRise_pos_of_ne_zero ?_).ne'
      rw [hu]
      rcases h.outer j x.2.2 with h' | h' <;> linarith
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  refine ⟨branchLift p ε (deriv coneRise u) e₁ v, (hker _).2 ⟨?_, ?_⟩, ?_⟩
  · rw [fderiv_branchEquation]
    show deriv coneRise u * _ - _ = 0
    rcases hε with rfl | rfl <;> simp [branchLift]
  · have : bendSliceLinear r p (branchLift p ε (deriv coneRise u) e₁ v) = e₁ := by
      rw [bendSliceLinear_apply]
      refine Prod.ext (funext fun i => by simp [branchLift]) (Prod.ext ?_ rfl)
      simp only [branchLift, Function.update_idem]
      exact Function.update_eq_self_iff.2 he₁p.symm
    rw [this]
    exact he₁
  · refine Prod.ext (funext fun t => ?_) (he₁s.trans hw0.symm)
    obtain ⟨t, ht⟩ := t
    show (branchLift p ε (deriv coneRise u) e₁ v).2.1 t = _
    by_cases htp : t = p
    · subst htp
      simpa [branchLift] using hv ht
    · simpa [branchLift, Function.update_of_ne htp] using he₁t t ht htp

/-- The double of a cone on a cylinder: the family bent along the two branches of the curve. -/
noncomputable def IsBendable.bend (h : IsBendable σ p c J) : PBordSimplex (r + 1) m d k' 0 where
  I := J
  M := bentSet σ p c
  subset_box _ hx := h.subset_box hx
  isBounded := isBounded_bentSet
  isClosed _ hx hb := h.mem_of_mem_closure hx hb
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded isBounded_bentSet
      (fun _ hx hb => h.mem_of_mem_closure hx hb) hK hKc
  submersion _ hx := (h.submersive hx).1
  cut_submersive i j _ hx h1 h2 := (h.submersive hx).2 i j h1 h2

/-- The vertical vectors of the bent family on a branch: those that satisfy the derivative of
the equation of the branch and whose slice parts are vertical for the cylinder. -/
theorem IsBendable.mem_verticalSpace (h : IsBendable σ p c J) {x : Total (r + 1) d 0}
    (hx : x ∈ bentSet σ p c) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hxε : -(1 / 2) < ε * x.1 0)
    (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace (bentSet σ p c) x ↔
      v.2 p = deriv coneRise (ε * x.1 0 + x.2.1 p - 1 / 2) * (ε * v.1 0 + v.2 p) ∧
        ((fun i => v.1 i.succ, Function.update v.2 p 0) : (Fin r → ℝ) × (Fin d → ℝ)) ∈
          verticalSpace σ.M (bendSlicePoint p c x) := by
  obtain ⟨q, F, -, hF, -, hG, hker⟩ := h.exists_equation hx hε hxε
  unfold verticalSpace
  rw [tangentSpace_eq_ker hG ⟨x, hx, rfl⟩, tangentSpace_eq_ker hF ⟨_, hx.1, rfl⟩]
  show fderiv ℝ _ x.toAmbient (v.1, v.2, 0) = 0 ↔ _ ∧
    fderiv ℝ F (bendSlicePoint p c x).toAmbient
        (fun i => v.1 i.succ, Function.update v.2 p 0, 0) = 0
  rw [hker, fderiv_branchEquation, bendSliceLinear_apply, sub_eq_zero]
  exact and_congr_left fun _ => eq_comm

/-- The bent family is invariant under negating the new coordinate. -/
theorem neg_mem_bentSet {x : Total (r + 1) d 0} (hx : x ∈ bentSet σ p c) :
    ((Function.update x.1 0 (-(x.1 0)), x.2) : Total (r + 1) d 0) ∈ bentSet σ p c := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨?_, h2, by simpa using h3⟩
  have : bendSlicePoint p c (Function.update x.1 0 (-(x.1 0)), x.2) = bendSlicePoint p c x :=
    Prod.ext (funext fun i => by simp [bendSlicePoint, Fin.succ_ne_zero]) rfl
  rw [this]
  exact h1

end Family

end CobordismSingularities
