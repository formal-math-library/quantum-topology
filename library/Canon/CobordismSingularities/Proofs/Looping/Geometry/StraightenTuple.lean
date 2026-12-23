import Canon.CobordismSingularities.Proofs.Looping.Geometry.FoldPart
import Canon.CobordismSingularities.Proofs.Looping.Geometry.Straighten

/-!
# Straightened tuples

The part of a structured family in a gap of the first direction, straightened at the time of the
weights, is a structured family with the moved intervals; with the parts in all gaps it gives the
straightened tuple.  For this no point may be over an interval of the first direction, as when
the dimension is at most the number of the other directions.

## Main definitions

* `CobordismSingularities.Looping.straightIntervals w I`: all intervals at the time of the weights.
* `CobordismSingularities.Looping.straightTuple hnd p w t`: the straightened tuple.

## Main results

* `CobordismSingularities.Looping.exists_strSimplex_straighten`: one gap of one family.
* `CobordismSingularities.Looping.straightTuple_spatial`, `straightTuple_zero`.
-/

open HigherBord Bundle CobordismSingularities.Reduction Function Real
open CobordismProgram.Retract (weightTime contDiff_weightTime weightTime_mem_Icc
  weightTime_eq_stepTime)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Looping

variable {r R n d l l' j p : ℕ} {K : Fin (d + 1) → ℕ}

/-- The intervals of the first direction on the way to standard ones, the others kept. -/
def straightIntervals (w : Fin (l + 1) → ℝ) (I : ∀ i, IntSimplex (K i) l) :
    ∀ i, IntSimplex (K i) l :=
  consIntervals (blendIntervals w (I 0)) fun i => I i.succ

/-! ### The map in coordinates -/

/-- The straightening with centre `c` in coordinates. -/
def straightAmbient (p R : ℕ) (w : Fin (l + 1) → ℝ) (c : ℝ) (e : Ambient r (d + 1) l) :
    Ambient R (d + 1) l :=
  (enumCLM (p + ·) (strictMono_add_left p).injective r R (weightTime w e.2.2) e.1 +
      squash (e.2.1 0) • enumOffset (p + ·) R (weightTime w e.2.2) 1,
    Fin.cons ((1 - weightTime w e.2.2) * e.2.1 0 + weightTime w e.2.2 * c) (Fin.tail e.2.1),
    e.2.2)

/-- The offset is linear in the constant. -/
theorem enumOffset_eq_smul {e : ℕ → ℕ} (he : Injective e) (R : ℕ) (t c : ℝ) :
    enumOffset e R t c = c • enumOffset e R t 1 := by
  funext i
  simp only [enumOffset, enumPath, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add]
  by_cases h : ∃ j, e j = (i : ℕ)
  · obtain ⟨j, hj⟩ := h
    rw [← hj]
    cases j with
    | zero => rw [enumShift_apply_zero he, enumShift_apply_zero he]; ring
    | succ j => simp [enumShift_apply_succ he]
  · rw [not_exists] at h
    simp [enumShift_apply_of_notMem h]

/-- In `ℝ^∞` the positions move along the path. -/
theorem extendZero_straightAmbient {R : ℕ} (hR : enumDim (p + ·) r ≤ R) (u c : ℝ)
    (v : Fin r → ℝ) :
    extendZero R (enumCLM (p + ·) (strictMono_add_left p).injective r R u v +
        c • enumOffset (p + ·) R u 1) = enumPath (p + ·) u c (extendZero r v) := by
  rw [← enumOffset_eq_smul (strictMono_add_left p).injective]
  exact extendZero_enumCLM_add (strictMono_add_left p) hR u c v

/-- The map is smooth. -/
theorem contDiff_straightAmbient (p R : ℕ) (w : Fin (l + 1) → ℝ) (c : ℝ) :
    ContDiff ℝ ∞ (straightAmbient (r := r) (d := d) p R w c) := by
  have hu : ContDiff ℝ ∞ fun e : Ambient r (d + 1) l => weightTime w e.2.2 :=
    (contDiff_weightTime w).comp (contDiff_snd.comp contDiff_snd)
  have ht : ∀ i : Fin (d + 1), ContDiff ℝ ∞ fun e : Ambient r (d + 1) l => e.2.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ squash := contDiff_arctan.comp (contDiff_id.sub contDiff_const)
  refine ((((contDiff_enumCLM (strictMono_add_left p).injective r R).comp hu).clm_apply
    contDiff_fst).add ((hs.comp (ht 0)).smul ((contDiff_enumOffset (p + ·) R 1).comp hu))).prodMk
      (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) (contDiff_snd.comp contDiff_snd))
  cases i using Fin.cases with
  | zero => simpa using ((contDiff_const.sub hu).mul (ht 0)).add (hu.mul contDiff_const)
  | succ i => simpa [Fin.tail] using ht i.succ

/-- The derivative of the squash. -/
theorem hasDerivAt_squash (t : ℝ) : HasDerivAt squash (1 / (1 + (t - 1 / 2) ^ 2)) t := by
  have h := (hasDerivAt_arctan (t - 1 / 2)).comp t ((hasDerivAt_id t).sub_const (1 / 2))
  rw [mul_one] at h
  exact h

/-- The derivative along vectors that keep the parameter. -/
theorem fderiv_straightAmbient (p R : ℕ) (w : Fin (l + 1) → ℝ) (c : ℝ) (x : Ambient r (d + 1) l)
    (a : Fin r → ℝ) (b : Fin (d + 1) → ℝ) :
    fderiv ℝ (straightAmbient p R w c) x (a, b, 0) =
      (enumCLM (p + ·) (strictMono_add_left p).injective r R (weightTime w x.2.2) a +
          (b 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2)) • enumOffset (p + ·) R (weightTime w x.2.2) 1,
        Fin.cons ((1 - weightTime w x.2.2) * b 0) (Fin.tail b), 0) := by
  set u := weightTime w x.2.2 with hu
  set A := enumCLM (p + ·) (strictMono_add_left p).injective r R u
  set B := enumOffset (p + ·) R u 1
  have hl : HasDerivAt (fun τ : ℝ => straightAmbient p R w c (x + τ • ((a, b, 0) :
      Ambient r (d + 1) l))) (fderiv ℝ (straightAmbient p R w c) x (a, b, 0)) 0 :=
    ((contDiff_straightAmbient p R w c).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
      (a, b, 0)
  have heq : (fun τ : ℝ => straightAmbient p R w c (x + τ • ((a, b, 0) : Ambient r (d + 1) l))) =
      fun τ : ℝ => ((A x.1 + τ • A a + squash (x.2.1 0 + τ * b 0) • B,
        Fin.cons ((1 - u) * (x.2.1 0 + τ * b 0) + u * c) (Fin.tail x.2.1 + τ • Fin.tail b),
        x.2.2) : Ambient R (d + 1) l) := by
    funext τ
    simp [straightAmbient, A, B, hu]
    rfl
  have h1 : HasDerivAt (fun τ : ℝ => x.2.1 0 + τ * b 0) (b 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b 0)).const_add (x.2.1 0)
  have h2 : HasDerivAt (fun τ : ℝ => squash (x.2.1 0 + τ * b 0))
      (1 / (1 + (x.2.1 0 - 1 / 2) ^ 2) * b 0) 0 := by
    have h := (hasDerivAt_squash (x.2.1 0 + 0 * b 0)).comp (0 : ℝ) h1
    rwa [zero_mul, add_zero] at h
  rw [heq] at hl
  refine hl.unique (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const 0 x.2.2)))
  · refine HasDerivAt.congr_deriv (((hasDerivAt_id (0 : ℝ)).smul_const (A a)).const_add (A x.1)
      |>.add (h2.smul_const B)) ?_
    rw [one_smul, one_div_mul_eq_div]
  · refine hasDerivAt_pi.2 fun i => ?_
    cases i using Fin.cases with
    | zero => simpa using (h1.const_mul (1 - u)).add_const (u * c)
    | succ i =>
      simpa [Fin.tail] using ((hasDerivAt_id (0 : ℝ)).mul_const (b i.succ)).const_add (x.2.1 i.succ)

/-- The times other than the first are kept by the derivative. -/
theorem fderiv_straightAmbient_succ (p R : ℕ) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (x e : Ambient r (d + 1) l) (i : Fin d) :
    (fderiv ℝ (straightAmbient p R w c) x e).2.1 i.succ = e.2.1 i.succ := by
  let pr : Ambient R (d + 1) l →L[ℝ] ℝ := (ContinuousLinearMap.proj i.succ).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let pr₀ : Ambient r (d + 1) l →L[ℝ] ℝ := (ContinuousLinearMap.proj i.succ).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have h1 := pr.hasFDerivAt.comp x
    ((contDiff_straightAmbient (r := r) p R w c).differentiable (by simp) x).hasFDerivAt
  rw [show pr ∘ straightAmbient p R w c = pr₀ from
    funext fun y => by simp [pr, pr₀, straightAmbient, Fin.tail]] at h1
  exact (congrArg (fun L => L e) (h1.unique pr₀.hasFDerivAt) :)

/-- The derivative is injective. -/
theorem injective_fderiv_straightAmbient {R : ℕ} (hR : enumDim (p + ·) r ≤ R)
    (w : Fin (l + 1) → ℝ) (c : ℝ) (x : Ambient r (d + 1) l) :
    Injective (fderiv ℝ (straightAmbient p R w c) x) := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  obtain ⟨a, b, s⟩ := e
  have hs : s = 0 := (fderiv_simplexCoord (contDiff_straightAmbient p R w c) (fun _ => rfl) x
    (a, b, s)).symm.trans (congrArg (fun z => z.2.2) he)
  subst hs
  rw [fderiv_straightAmbient] at he
  obtain ⟨h1, h2, -⟩ : _ ∧ Fin.cons ((1 - weightTime w x.2.2) * b 0) (Fin.tail b) =
      (0 : Fin (d + 1) → ℝ) ∧ _ :=
    ⟨congrArg (fun z => z.1) he, congrArg (fun z => z.2.1) he, trivial⟩
  have htail : Fin.tail b = 0 := funext fun i => by simpa using congrFun h2 i.succ
  have h3 := congrArg (extendZero R) h1
  rw [extendZero_straightAmbient hR] at h3
  have h4 : enumPath (p + ·) (weightTime w x.2.2) (b 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2))
      (extendZero r a) = enumPath (p + ·) (weightTime w x.2.2) 0 0 := by
    rw [h3]
    have h0 := enumPath_smul (strictMono_add_left p).injective (weightTime w x.2.2) 0 0
    simp only [zero_smul] at h0
    rw [h0]
    exact funext fun i => by simp [extendZero]
  have hb : b 0 = 0 := by
    have h0 := congrFun h2 0
    simp only [Fin.cons_zero, Pi.zero_apply] at h0
    by_cases hu : weightTime w x.2.2 = 1
    · rw [hu] at h4
      have h5 : enumPath (p + ·) 1 (b 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2)) (extendZero r a) (p + 0) =
          enumPath (p + ·) 1 0 0 (p + 0) := congrFun h4 (p + 0)
      rw [enumPath_apply_zero (strictMono_add_left p).injective,
        enumPath_apply_zero (strictMono_add_left p).injective] at h5
      have h6 : b 0 / (1 + (x.2.1 0 - 1 / 2) ^ 2) = 0 := by linarith
      exact (div_eq_zero_iff.1 h6).resolve_right (by positivity)
    · exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Ne.symm hu))
  have ha : a = 0 := by
    rw [hb, zero_div] at h4
    exact extendZero_injective r
      ((enumPath_injective (strictMono_add_left p).injective _ _ h4).trans
        (funext fun i => by simp [extendZero]))
  refine Prod.ext ha (Prod.ext ?_ rfl)
  rw [← Fin.cons_self_tail b, hb, htail]
  exact funext fun i => by cases i using Fin.cases <;> simp

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The straightened part of a structured family in a gap. -/
theorem exists_strSimplex_straighten (p : ℕ) (w : Fin (l + 1) → ℝ)
    (σ : StrSimplex F E r n (d + 1) K l) (hnd : n ≤ d) (a : Fin (K 0)) :
    ∃ τ : StrSimplex F E (enumDim (p + ·) r) n (d + 1) K l,
      τ.I = straightIntervals w σ.I ∧
      τ.graphInf = straighten p w (σ.I 0) '' (σ.graphInf ∩ gapSet (σ.I 0) a) := by
  set R := enumDim (p + ·) r
  set Ψ : Ambient r (d + 1) l → Ambient R (d + 1) l := straightAmbient p R w (gapCentre a)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_straightAmbient p R w _
  let U : Set (Total r (d + 1) l) := {x | Gap (σ.I 0) a (x.2.1 0) x.2.2}
  have hU : IsOpen U := by
    have ht : Continuous fun x : Total r (d + 1) l => x.2.1 0 :=
      (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
    have hs : Continuous fun x : Total r (d + 1) l => x.2.2 := continuous_snd.comp continuous_snd
    exact (isOpen_lt (((σ.I 0).continuous_b _).comp hs) ht).inter
      (isOpen_lt ht (((σ.I 0).continuous_a _).comp hs))
  have hpt : ∀ x : Total r (d + 1) l, (imagePoint Ψ x).toInf =
      straightPoint p (ExtSimplex.stepTime w x.2.2) (gapCentre a) x.toInf := fun x => by
    refine Prod.ext ?_ rfl
    exact extendZero_straightAmbient le_rfl (weightTime w x.2.2.1) (squash (x.2.1 0)) x.1
  have hΦ : ∀ x ∈ σ.M ∩ U, ∀ u ∈ verticalSpace σ.M x, ∀ v : TotalSpace F E,
      straighten p w (σ.I 0) ((x.toInf, (extendZero r u.1, u.2)), v) =
        (((imagePoint Ψ x).toInf,
          (extendZero R (imageVec Ψ x u).1, (imageVec Ψ x u).2)), v) := by
    intro x hx u _ v
    rw [straighten_eq (z := ((x.toInf, (extendZero r u.1, u.2)), v)) hx.2, hpt, imageVec_apply,
      fderiv_straightAmbient]
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    exact (extendZero_straightAmbient le_rfl (weightTime w x.2.2.1) _ u.1).symm
  have hgap : ∀ x ∈ σ.M ∩ U, Gap (blendIntervals w (σ.I 0)) a ((imagePoint Ψ x).2.1 0) x.2.2 :=
    fun x hx => gap_blendIntervals w hx.2
  obtain ⟨τ, hI, -, hG⟩ := exists_strSimplex_image σ hU rfl hΨ (fun _ => rfl)
    (fun x _ y _ h => by
      have h' : straightPoint p (ExtSimplex.stepTime w x.2.2) (gapCentre a) x.toInf =
          straightPoint p (ExtSimplex.stepTime w y.2.2) (gapCentre a) y.toInf := by
        rw [← hpt, ← hpt, h]
      rw [show x.2.2 = y.2.2 from (congrArg (fun z => z.2.2) h :)] at h'
      exact Total.toInf_injective (straightPoint_injective _ _ _ h'))
    (fun x _ => injective_fderiv_straightAmbient le_rfl w _ _)
    (straightIntervals w σ.I)
    (fun x hx i => by
      cases i using Fin.cases with
      | zero =>
        obtain ⟨h1, h2⟩ := (hgap x hx).mem_box
        exact ⟨((blendIntervals w (σ.I 0)).lt 0 _).trans h1,
          h2.trans ((blendIntervals w (σ.I 0)).lt _ _)⟩
      | succ i => exact σ.subset_box x hx.1 i.succ)
    (by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
      refine isBounded_iff_forall_norm_le.2 ⟨max (max C 0) (π / 2), ?_⟩
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine (pi_norm_le_iff_of_nonneg (le_trans (le_max_right C 0) (le_max_left _ _))).2
        fun i => ?_
      have h : (imagePoint Ψ x).toInf.1 i = enumPath (p + ·) (ExtSimplex.stepTime w x.2.2)
          (squash (x.2.1 0)) (extendZero r x.1) i := congrFun (congrArg Prod.fst (hpt x)) i
      simp only [HigherBord.Total.toInf, extendZero, i.2, ↓reduceDIte, Fin.eta] at h
      obtain ⟨ht₀, ht₁⟩ := weightTime_mem_Icc w x.2.2.1
      rw [Real.norm_eq_abs, h]
      refine abs_enumPath_le (strictMono_add_left p).injective ht₀ ht₁
        ((abs_le.2 ⟨(arctan_mem_Ioo _).1.le, (arctan_mem_Ioo _).2.le⟩).trans (le_max_right _ _))
        (fun j => ?_) _
      unfold extendZero
      split_ifs
      · exact ((norm_le_pi_norm _ _).trans (hC _ ⟨_, hx.1, rfl⟩)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · simp)
    (fun Q hQ hQc => by
      have htail : Continuous fun q : (Fin (d + 1) → ℝ) × ExtSimplex l =>
          ((Fin.tail q.1, q.2) : (Fin d → ℝ) × ExtSimplex l) :=
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
          continuous_snd
      obtain ⟨Q₁, hQ₁, hQ₁c, hQ₁g, hQ₁m⟩ := exists_isCompact_gap σ.I a
        (Q' := (fun q => (Fin.tail q.1, q.2)) '' Q)
        (by
          rintro _ ⟨q, hq, rfl⟩ i
          exact hQ hq i.succ)
        (hQc.image htail)
      have hstrict : σ.M ∩ Prod.snd ⁻¹' Q₁ ⊆ U := by
        rintro x ⟨hx, hxQ⟩
        obtain ⟨h1, h2, -⟩ := hQ₁g _ hxQ
        exact ⟨h1.lt_of_ne fun e => avoids_first σ.toPBordSimplex hnd hx a.castSucc
            ⟨((σ.I 0).lt _ _).le.trans h1, e.ge⟩,
          h2.lt_of_ne fun e => avoids_first σ.toPBordSimplex hnd hx a.succ
            ⟨e.ge, h2.trans ((σ.I 0).lt _ _).le⟩⟩
      have h : (σ.M ∩ U) ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' Q) =
          (σ.M ∩ Prod.snd ⁻¹' Q₁) ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' Q) :=
        Set.ext fun x => ⟨fun h => ⟨⟨h.1.1, hQ₁m x.2 ⟨_, h.2, rfl⟩ h.1.2⟩, h.2⟩,
          fun h => ⟨⟨h.1.1, hstrict h.1⟩, h.2⟩⟩
      rw [h]
      exact (σ.proper Q₁ hQ₁ hQ₁c).inter_right
        (hQc.isClosed.preimage (continuous_snd.comp (continuous_imagePoint hΨ))))
    (fun i i₀ x hx h1 h2 => by
      cases i using Fin.cases with
      | zero => exact absurd ⟨h1, h2⟩ ((hgap x hx).not_mem i₀)
      | succ i =>
        have he : (cutProj R (d + 1) l i.succ).comp (fderiv ℝ Ψ x.toAmbient).toLinearMap =
            cutProj r (d + 1) l i.succ := by
          refine LinearMap.ext fun e => Prod.ext (funext fun b => ?_)
            (fderiv_simplexCoord hΨ (fun _ => rfl) _ e)
          obtain ⟨b', hb'⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_lt_of_le (Fin.succ_pos i) b.2))
          show (fderiv ℝ Ψ x.toAmbient e).2.1 b.1 = e.2.1 b.1
          rw [← hb']
          exact fderiv_straightAmbient_succ _ _ _ _ _ _ _
        rw [he]
        exact σ.cut_submersive i.succ i₀ x hx.1 h1 h2)
    (straighten p w (σ.I 0)) hΦ
  refine ⟨τ, hI, hG.trans (congrArg _ (Set.ext fun z => and_congr_right fun hz => ?_))⟩
  obtain ⟨q, rfl⟩ := hz
  exact ⟨fun ⟨x, hx, hxq⟩ => by
      obtain rfl := Total.toInf_injective hxq
      exact hx.2,
    fun h => ⟨q.1.1, ⟨q.2.1, h⟩, rfl⟩⟩

/-- The straightened graphs form a tuple. -/
theorem isTuple_straighten (hnd : n ≤ d) (p : ℕ) (w : Fin (l + 1) → ℝ)
    (t : StableStrTuple F E n (d + 1) j K l) :
    (∃ r : ℕ, ∀ β : Fin j, ∃ σ : StrSimplex F E r n (d + 1) K l,
        σ.I = straightIntervals w t.1.1 ∧ σ.graphInf = straighten p w (t.1.1 0) '' t.1.2 β) ∧
      Pairwise (Function.onFun Disjoint fun β =>
        GraphInf.support F E (straighten p w (t.1.1 0) '' t.1.2 β)) := by
  obtain ⟨⟨r, hr⟩, hdisj⟩ := t.2
  have hav := avoids_tuple t hnd
  refine ⟨⟨enumDim (p + ·) r, fun β => ?_⟩, fun β β' hne => Set.disjoint_left.2 ?_⟩
  · obtain ⟨σ, hσI, hσG⟩ := hr β
    choose τ hI hG using exists_strSimplex_straighten p w σ hnd
    have hdis : Pairwise (Function.onFun Disjoint fun a => (τ a).M) := fun a b hab =>
      Set.disjoint_left.2 fun x hx hx' => by
        have h : ∀ c, x ∈ (τ c).M → Gap (blendIntervals w (σ.I 0)) c (x.2.1 0) x.2.2 := by
          intro c hc
          have hm : x.toInf ∈ (fun z : GraphInf F E (d + 1) l => z.1.1) '' (τ c).graphInf := by
            rw [(τ c).image_graphInf]
            exact ⟨x, hc, rfl⟩
          rw [hG] at hm
          obtain ⟨_, ⟨z, ⟨-, hz⟩, rfl⟩, he⟩ := hm
          have h1 := gap_blendIntervals w (show Gap (σ.I 0) c _ _ from hz)
          rw [straighten_eq (show Gap (σ.I 0) c _ _ from hz)] at he
          have hs : z.1.1.2.2 = x.2.2 := congrArg (fun y => y.2.2) he
          have ht : _ = x.2.1 0 := congrFun (congrArg (fun y => y.2.1) he) 0
          rw [hs] at h1
          simp only [straightStep, straightPoint, Fin.cons_zero, hs] at ht
          rwa [ht] at h1
        exact hab ((h a hx).unique (h b hx'))
    obtain ⟨τ', hI', hG'⟩ := StrSimplex.exists_iUnion_graphInf _ τ hI hdis
    refine ⟨τ', hI'.trans (by rw [hσI]), hG'.trans ?_⟩
    simp only [hG, ← Set.image_iUnion, hσI, hσG]
    refine congrArg _ (Set.ext fun z => ?_)
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨_, hz, _⟩ => hz, fun hz => (hav β).exists_gap hz |>.imp fun _ ha => ⟨hz, ha⟩⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, he⟩
    obtain ⟨a, ha⟩ := (hav β).exists_gap hz
    obtain ⟨a', ha'⟩ := (hav β').exists_gap hz'
    exact Set.disjoint_left.1 (hdisj hne) ⟨z, hz, rfl⟩
      ⟨z', hz', straighten_injective_point ha ha' he⟩

/-- A tuple straightened at the time of the weights. -/
def straightTuple (hnd : n ≤ d) (p : ℕ) (w : Fin (l + 1) → ℝ)
    (t : StableStrTuple F E n (d + 1) j K l) :
    StableStrTuple F E n (d + 1) j K l :=
  ⟨(straightIntervals w t.1.1, fun β => straighten p w (t.1.1 0) '' t.1.2 β),
    isTuple_straighten hnd p w t⟩

/-- Straightening commutes with the maps of parameters. -/
theorem straightTuple_spatial (hnd : n ≤ d) (p : ℕ) (f : Fin (l' + 1) → Fin (l + 1))
    (w : Fin (l + 1) → ℝ)
    (t : StableStrTuple F E n (d + 1) j K l) :
    (straightTuple hnd p w t).spatial f = straightTuple hnd p (w ∘ f) (t.spatial f) := by
  refine Subtype.ext (Prod.ext ?_ (funext fun β => preimage_map_straighten f w _ _))
  refine (consIntervals_spatial _ _ f).trans ?_
  exact congrArg (consIntervals · _) (blendIntervals_spatial f w _)

/-- At the weights zero nothing moves. -/
theorem straightTuple_zero (hnd : n ≤ d) (p : ℕ) (t : StableStrTuple F E n (d + 1) j K l) :
    straightTuple hnd p (fun _ => 0) t = t := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · cases i using Fin.cases <;> simp [straightTuple, straightIntervals, consIntervals]
  · exact (Set.image_congr fun z _ => straighten_zero p _ z).trans (Set.image_id' _)

end CobordismSingularities.Looping
