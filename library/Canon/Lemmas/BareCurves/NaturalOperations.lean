/-
Operations on fields of endomorphisms that commute with conjugation.
-/
import Canon.Lemmas.BareCurves.Linear.EndoFields
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Form

/-!
# Natural operations on endomorphisms

An operation on endomorphisms of a vector space that commutes with conjugation acts on fields of
endomorphisms of the tangent spaces of a manifold.  It takes smooth fields to smooth ones, and it is
uniformly continuous on compact sets for the distances that an almost complex structure and a form
that tames it define.

## Main results

* `BareCurves.exists_forall_isWithin_of_conj`: it is uniformly continuous.
* `BareCurves.contMDiffAt_of_conj`: it takes smooth fields to smooth fields.
-/

open Bundle Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The coordinates near the point `a` of an endomorphism at the point `x`. -/
private abbrev coordinatesNear (a x : X) (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    E →L[ℝ] E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E (TangentSpace 𝓘(ℝ, E)) a x a x B

/-- At the point `a` itself the coordinates are those of the model space. -/
private theorem coordinatesNear_self (a : X)
    (B : TangentSpace 𝓘(ℝ, E) a →L[ℝ] TangentSpace 𝓘(ℝ, E) a) : coordinatesNear a a B = B := by
  have ha := FiberBundle.mem_baseSet_trivializationAt' (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) a
  let T := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).continuousLinearEquivAt ℝ _ ha
  have hT (v : E) : T v = v :=
    (tangentBundleCore 𝓘(ℝ, E) X).coordChange_self (achart E a) a (mem_chart_source E a) v
  refine (ContinuousLinearMap.inCoordinates_eq ha ha).trans (ContinuousLinearMap.ext fun v => ?_)
  exact (hT _).trans (congrArg B (T.symm_apply_eq.2 (hT v).symm))

variable [FiniteDimensional ℝ E]

/-- Near a point the distances of endomorphisms are comparable with those of their coordinates. -/
private theorem exists_eventually_norm_sub_le {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (a : X) : ∃ C > 0, ∀ᶠ x in 𝓝 a,
      ∀ B B' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, ∀ δ ≥ 0,
        (IsWithin σ J δ x B B' → ‖coordinatesNear a x B - coordinatesNear a x B'‖ ≤ C * δ) ∧
        (‖coordinatesNear a x B - coordinatesNear a x B'‖ ≤ δ → IsWithin σ J (C * δ) x B B') := by
  let t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) a
  have ha : a ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' a
  let f (x : X) := Manifold.localTwoForm 𝓘(ℝ, E) X σ.toFun a (chartAt E a x)
  have hf : ContinuousAt f a := by
    have h := σ.contDiffWithinAt a
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact ContinuousAt.comp (f := chartAt E a) h.continuousAt
      ((chartAt E a).continuousAt (mem_chart_source E a))
  have hF : ContinuousAt (fun x => coordinatesNear a x (J x)) a :=
    ((continuousAt_hom_bundle _ _).1 (hJ.contMDiff a).continuousAt).2
  have h0 {x : X} (hx : x ∈ t.baseSet) (B) (v : TangentSpace 𝓘(ℝ, E) x) :
      coordinatesNear a x B (t.continuousLinearEquivAt ℝ x hx v) =
        t.continuousLinearEquivAt ℝ x hx (B v) := by
    rw [coordinatesNear, ContinuousLinearMap.inCoordinates_eq hx hx]
    exact congrArg (fun v => t.continuousLinearEquivAt ℝ x hx (B v))
      ((t.continuousLinearEquivAt ℝ x hx).symm_apply_apply v)
  have h1 {x : X} (hx : x ∈ t.baseSet) (v : TangentSpace 𝓘(ℝ, E) x) : σ.toFun x ![v, J x v] =
      f x ![t.continuousLinearEquivAt ℝ x hx v,
        coordinatesNear a x (J x) (t.continuousLinearEquivAt ℝ x hx v)] := by
    have h2 (v : TangentSpace 𝓘(ℝ, E) x) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a) x v = t.continuousLinearEquivAt ℝ x hx v := by
      have h3 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hx
      exact (congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E => L v) h3).symm.trans
        (congrFun (Trivialization.coe_continuousLinearEquivAt_eq _ hx).symm v)
    rw [h0, ← h2, ← h2]
    exact Symplectic.GromovCompactness.symplectic_apply_eq_chart σ hx v (J x v)
  obtain ⟨c, hc, C, hC, hcC⟩ := exists_eventually_mul_sq_le hf hF fun u hu => by
    obtain ⟨w, rfl⟩ := (t.continuousLinearEquivAt ℝ a ha).surjective u
    exact (hσ a w fun h => hu (by rw [h, map_zero])).trans_eq (h1 ha w)
  refine ⟨√((C + 1) / c), by positivity, ?_⟩
  filter_upwards [hcC, t.open_baseSet.mem_nhds ha] with x hx hxt B B' δ hδ
  let T := t.continuousLinearEquivAt ℝ x hxt
  have h2 (v : TangentSpace 𝓘(ℝ, E) x) :
      (coordinatesNear a x B - coordinatesNear a x B') (T v) = T ((B - B') v) := by
    rw [sub_apply, h0, h0, ← map_sub]
    rfl
  constructor <;> intro h
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    obtain ⟨v, rfl⟩ := T.surjective u
    have h3 : c * ‖T ((B - B') v)‖ ^ 2 ≤ δ ^ 2 * (C * ‖T v‖ ^ 2) :=
      ((hx _).1.trans_eq (h1 hxt _).symm).trans ((h v).trans
        (mul_le_mul_of_nonneg_left ((h1 hxt v).trans_le (hx _).2) (sq_nonneg δ)))
    rw [h2, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖T v‖)]
  · intro v
    have h3 : ‖T ((B - B') v)‖ ≤ δ * ‖T v‖ := (congrArg norm (h2 v)).symm.trans_le
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    calc _ ≤ C * ‖T ((B - B') v)‖ ^ 2 := (h1 hxt _).trans_le (hx _).2
      _ ≤ (C + 1) * (δ * ‖T v‖) ^ 2 := by gcongr; exact (lt_add_one C).le
      _ = (√((C + 1) / c) * δ) ^ 2 * (c * ‖T v‖ ^ 2) := by
          rw [mul_pow (√_), Real.sq_sqrt (by positivity)]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hx _).1.trans_eq (h1 hxt v).symm) (sq_nonneg _)

variable {ι : Type} [Fintype ι] {Φ : (ι → E →L[ℝ] E) → E →L[ℝ] E}
  (hΦ : ∀ (T : E ≃L[ℝ] E) A, Φ (fun j => (T : E →L[ℝ] E) ∘L A j ∘L (T.symm : E →L[ℝ] E)) =
    (T : E →L[ℝ] E) ∘L Φ A ∘L (T.symm : E →L[ℝ] E))

include hΦ

omit [FiniteDimensional ℝ E] [Fintype ι] in
/-- Operations that commute with conjugation commute with coordinates. -/
private theorem coordinatesNear_of_conj {a x : X}
    (hx : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).baseSet)
    (A : ι → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    coordinatesNear a x (Φ A) = Φ fun j => coordinatesNear a x (A j) :=
  let T := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).continuousLinearEquivAt ℝ x hx
  (ContinuousLinearMap.inCoordinates_eq hx hx).trans ((hΦ T A).symm.trans
    (congrArg Φ (funext fun j => (ContinuousLinearMap.inCoordinates_eq hx hx).symm)))

/-- **Operations on endomorphisms that commute with conjugation** are uniformly continuous on
compact sets. -/
theorem exists_forall_isWithin_of_conj {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {P : Type} [TopologicalSpace P]
    {A : ι → P → EndoField E X} {Q : Set (P × X)} (hQ : IsCompact Q)
    (hA : ∀ j, ∀ q ∈ Q, ContinuousAt (fun q : P × X => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (A j q.1 q.2)) q)
    (hΦ' : ∀ q ∈ Q, ContinuousAt Φ fun j => structureAt (A j q.1) q.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ Q, ∀ A' : ι → TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2,
      (∀ j, IsWithin σ J δ q.2 (A' j) (A j q.1 q.2)) →
        IsWithin σ J ε q.2 (Φ A') (Φ fun j => structureAt (A j q.1) q.2) := by
  refine hQ.induction_on (p := fun Q => ∃ δ > 0, ∀ q ∈ Q,
    ∀ A' : ι → TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2,
      (∀ j, IsWithin σ J δ q.2 (A' j) (A j q.1 q.2)) →
        IsWithin σ J ε q.2 (Φ A') (Φ fun j => structureAt (A j q.1) q.2)) ⟨1, one_pos, by simp⟩
    (fun s t hst ⟨δ, h0, h⟩ => ⟨δ, h0, fun q hq => h q (hst hq)⟩)
    (fun s t ⟨δ, h0, h⟩ ⟨δ', h0', h'⟩ => ⟨min δ δ', lt_min h0 h0', fun q hq A' hA' => ?_⟩)
    fun q₀ hq₀ => ?_
  · rcases hq with hq | hq
    · exact h q hq A' fun j => isWithin_mono hσ (le_min h0.le h0'.le) (min_le_left _ _) (hA' j)
    · exact h' q hq A' fun j => isWithin_mono hσ (le_min h0.le h0'.le) (min_le_right _ _) (hA' j)
  obtain ⟨C, hC, hCx⟩ := exists_eventually_norm_sub_le hJ hσ q₀.2
  let b (q : P × X) (j : ι) : E →L[ℝ] E := coordinatesNear q₀.2 q.2 (A j q.1 q.2)
  have hb : ContinuousAt b q₀ := continuousAt_pi.2 fun j =>
    ((continuousAt_hom_bundle _ _).1 (hA j q₀ hq₀)).2
  have hb0 : b q₀ = fun j => structureAt (A j q₀.1) q₀.2 :=
    funext fun j => coordinatesNear_self _ _
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (hb0 ▸ hΦ' q₀ hq₀) (ε / (2 * C)) (by positivity)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((continuousAt_snd.eventually (hCx.and
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' q₀.2)))).and
    (Metric.continuousAt_iff'.1 hb (η / 2) (half_pos hη))), η / (4 * C), by positivity,
    fun q ⟨⟨hq, hqt⟩, hq'⟩ A' hA' => ?_⟩
  have h1 : dist (fun j => coordinatesNear q₀.2 q.2 (A' j)) (b q₀) < η := by
    refine (dist_triangle _ (b q) _).trans_lt ?_
    have h2 : dist (fun j => coordinatesNear q₀.2 q.2 (A' j)) (b q) ≤ η / 4 :=
      (dist_pi_le_iff (by positivity)).2 fun j => by
        have h3 := (hq (A' j) (A j q.1 q.2) _ (by positivity)).1 (hA' j)
        rw [dist_eq_norm]
        exact h3.trans_eq (by field_simp)
    linarith
  have h2 := hη' h1
  have h3 := hη' (hq'.trans (half_lt_self hη))
  have h4 := (congrArg₂ (fun B B' : E →L[ℝ] E => ‖B - B'‖) (coordinatesNear_of_conj hΦ hqt A')
    (coordinatesNear_of_conj hΦ hqt fun j => A j q.1 q.2)).trans_le
      ((dist_eq_norm _ _).symm.trans_le ((dist_triangle_right _ _ (Φ (b q₀))).trans
        (add_lt_add h2 h3).le))
  have h5 := (hq (Φ A') (Φ fun j => A j q.1 q.2) _ (by positivity)).2 h4
  rwa [← add_div, ← two_mul, mul_div_mul_left _ _ two_ne_zero, mul_div_cancel₀ _ hC.ne'] at h5

omit [FiniteDimensional ℝ E] in
/-- They take smooth fields to smooth fields. -/
theorem contMDiffAt_of_conj {F H P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace P] [ChartedSpace H P]
    {A : ι → P → EndoField E X} {q : P × X}
    (hA : ∀ j, ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (A j q.1 q.2)) q)
    (hΦ' : ContDiffAt ℝ ∞ Φ fun j => structureAt (A j q.1) q.2) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (Φ fun j => structureAt (A j q.1) q.2)) q := by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ?_⟩
  have h1 : ContMDiffAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ι → E →L[ℝ] E) ∞
      (fun r (j : ι) => coordinatesNear q.2 r.2 (A j r.1 r.2)) q :=
    contMDiffAt_pi_space.2 fun j => ((contMDiffAt_hom_bundle _).1 (hA j)).2
  refine (hΦ'.contMDiffAt.comp_of_eq h1 (funext fun j =>
    coordinatesNear_self _ _)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q.2).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' q.2))] with r hr
  exact coordinatesNear_of_conj hΦ hr fun j => A j r.1 r.2

end BareCurves
