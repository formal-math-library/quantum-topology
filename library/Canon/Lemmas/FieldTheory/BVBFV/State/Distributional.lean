/-
Regular functionals are distributional.
-/
import Canon.FieldTheory.BVBFV.DistributionalFunctional
import Canon.Lemmas.FieldTheory.BVBFV.State.Regular

/-!
# Regular functionals are distributional

The integral of a smooth kernel against fields tends to zero when one field tends to zero
uniformly on compact sets of the charts, and a graded symmetric function may have any entry moved
to the front.  Hence a regular functional is continuous in every field.

## Main results

* `BVBFV.tendsto_powerKernelValue`: continuity of the integral of a kernel in every field.
* `BVBFV.IsRegular.isDistributional`: regular functionals are distributional.
* `BVBFV.isDistributional_zero`, `BVBFV.IsDistributional.add`, `BVBFV.IsDistributional.smul`,
  `BVBFV.IsDistributional.mul`: distributional functionals form an algebra.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A smoothly vanishing sequence of forms vanishes uniformly on compact sets of a chart. -/
theorem TendsToZeroSmoothly.tendstoUniformlyOn {q : ℕ}
    {β : ℕ → (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (h : TendsToZeroSmoothly β)
    (c : P.N) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : K ⊆ (extChartAt (𝓡 n) c).target)
    (hc : IsCompact K) :
    TendstoUniformlyOn (fun j => Manifold.formInChartB (𝓡 n) c (β j)) 0 atTop K := by
  have h0 := h c 0 K hK hc
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro ε hε
  filter_upwards [h0 ε hε] with j hj u hu
  have h1 := hj u hu
  simp only [Pi.zero_apply, dist_zero_left, norm_iteratedFDeriv_zero] at h1 ⊢
  exact h1

/-- The fields at the entries, read in charts, with the one of index `p` left free. -/
def entryForms {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) (e : Fin m → P.N) (p : Fin m) (u : PowerVector n m)
    (a : EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree (i p))]→L[ℝ] ℝ) :
    ∀ k, EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree (i k))]→L[ℝ] ℝ :=
  Function.update
    (fun k => Manifold.formInChartB (𝓡 n) (e k) (stateFieldForm (i k) (β k)) (u k)) p a

/-- **The integral of a smooth kernel is continuous in every field**: it tends to zero when the
field of index `p` tends to zero smoothly and the others stay. -/
theorem tendsto_powerKernelValue {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    {γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ) (p : Fin m)
    (β : ℕ → ∀ k, (boundaryFields P).space (i k)) (hrest : ∀ j, ∀ k ≠ p, β j k = β 0 k)
    (hzero : TendsToZeroSmoothly fun j => stateFieldForm (i p) (β j p)) :
    Tendsto (fun j => powerKernelValue i γ (β j)) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ _e ∈ Fintype.piFinset (fun _ : Fin m => chartCentres P), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun e _ => ?_
  let S : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun v =>
    extChartAt (𝓡 n) (e v) '' tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e v))
  have hsub : ∀ v, tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e v)) ⊆
      (extChartAt (𝓡 n) (e v)).source := fun v =>
    Manifold.chartPartition_isSubordinate (𝓡 n) (e v)
  have hScpt : ∀ v, IsCompact (S v) := fun v =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e v)).mono (hsub v))
  have hST : ∀ v, S v ⊆ (extChartAt (𝓡 n) (e v)).target := by
    rintro v _ ⟨z, hz, rfl⟩
    exact (extChartAt (𝓡 n) (e v)).map_source (hsub v hz)
  set K : Set (PowerVector n m) := Set.univ.pi S with hK
  have hKcpt : IsCompact K := isCompact_univ_pi hScpt
  have hKU : K ⊆ powerTarget e := fun u hu v => hST v (hu v (Set.mem_univ v))
  have hopen : IsOpen (powerTarget (P := P) e) := by
    have : powerTarget e = Set.univ.pi fun v => (extChartAt (𝓡 n) (e v)).target := by
      ext u; simp [powerTarget]
    rw [this]
    exact isOpen_set_pi Set.finite_univ fun v _ => isOpen_extChartAt_target (e v)
  let d : Option (Fin m) → ℕ := fun o => o.elim q fun k => boundaryDegree (i k)
  let F : ∀ o, (EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree (i p))]→L[ℝ] ℝ) ×
      PowerVector n m → PowerVector n m [⋀^Fin (d o)]→L[ℝ] ℝ
    | none => fun z => kernelInChart γ e z.2
    | some k => fun z => (entryForms i (β 0) e p z.2 z.1 k).compContinuousLinearMap
        (ContinuousLinearMap.proj k)
  let w₀ : Fin (0 * (n + 1) + m * n) → PowerVector n m := fun a =>
    Pi.single (powerIndex n m a).1 (EuclideanSpace.single (powerIndex n m a).2 1)
  let L : List (Option (Fin m)) := none :: (List.finRange m).map some
  let H : (EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree (i p))]→L[ℝ] ℝ) ×
      PowerVector n m → ℝ := fun z =>
    powerWeight e z.2 * wedgeValue (L.map fun o => (⟨d o, F o z⟩ : HomForm _)) w₀
  have hH : ∀ j u, powerWeight e u * kernelCoeff i γ (β j) e u =
      H (Manifold.formInChartB (𝓡 n) (e p) (stateFieldForm (i p) (β j p)) (u p), u) := by
    intro j u
    show _ = powerWeight e u * _
    rw [kernelCoeff_eq, List.ofFn_eq_map]
    simp only [L, List.map_cons, List.map_map]
    congr 1
    refine congrArg (fun l => wedgeValue (_ :: l) _) (List.map_congr_left fun k _ => ?_)
    refine congrArg (fun a => (⟨_, a⟩ : HomForm (PowerVector n m))) (congrArg (fun a =>
      ContinuousAlternatingMap.compContinuousLinearMap a (ContinuousLinearMap.proj k)) ?_)
    rcases eq_or_ne k p with rfl | hk
    · exact (Function.update_self k _ fun k =>
        Manifold.formInChartB (𝓡 n) (e k) (stateFieldForm (i k) (β 0 k)) (u k)).symm
    · rw [hrest j k hk]
      exact (Function.update_of_ne hk _ fun k =>
        Manifold.formInChartB (𝓡 n) (e k) (stateFieldForm (i k) (β 0 k)) (u k)).symm
  have hHcont : ContinuousOn H (Set.univ ×ˢ powerTarget e) := by
    refine ((continuousOn_powerWeight e).comp continuousOn_snd fun z hz => hz.2).mul
      (continuousOn_wedgeValue_apply L d (fun o _ => ?_) w₀)
    intro w
    rcases o with _ | k
    · exact ((continuous_eval_const w).comp_continuousOn (hγ e).continuousOn).comp
        continuousOn_snd fun z hz => hz.2
    · rcases eq_or_ne k p with rfl | hk
      · simp only [F, entryForms, Function.update_self]
        exact ((continuous_eval_const (w · k)).comp continuous_fst).continuousOn
      · simp only [F, entryForms, Function.update_of_ne hk]
        have h : ContinuousOn (fun u : PowerVector n m =>
            Manifold.formInChartB (𝓡 n) (e k) (stateFieldForm (i k) (β 0 k)) (u k))
              (powerTarget e) :=
          ((isSmoothForm_boundaryForm (i k) (β 0 k)) (e k)).continuousOn.comp
            (continuous_apply k).continuousOn fun u hu => hu k
        exact ((continuous_eval_const (w · k)).comp_continuousOn h).comp continuousOn_snd
          fun z hz => hz.2
  have hH0 : ∀ u, H (0, u) = 0 := fun u =>
    mul_eq_zero_of_right _ (wedgeValue_eq_zero_of_mem (q := boundaryDegree (i p)) (List.mem_map.2
      ⟨some p, List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange p)), by
        simp only [F, entryForms, Function.update_self]
        rfl⟩) w₀)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / ((volume K).toReal + 1)
  have hvol : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by positivity
  have hev : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree (i p))]→L[ℝ] ℝ),
      ∀ u ∈ K, ‖H (a, u)‖ ≤ δ := by
    refine hKcpt.eventually_forall_of_forall_eventually fun u hu => ?_
    have hc : ContinuousAt H (0, u) := hHcont.continuousAt
      ((isOpen_univ.prod hopen).mem_nhds ⟨Set.mem_univ _, hKU hu⟩)
    have := hc.norm
    rw [ContinuousAt, hH0, norm_zero] at this
    exact (this.eventually (Iic_mem_nhds hδ))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have huni := Metric.tendstoUniformlyOn_iff.1
    (hzero.tendstoUniformlyOn (e p) (hST p) (hScpt p)) η hη
  filter_upwards [huni] with j hj
  have hterm : kernelTerm i γ (β j) e = ∫ u in K, powerWeight e u * kernelCoeff i γ (β j) e u := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hopen.measurableSet hKU fun u hu => ?_
    obtain ⟨v, hv⟩ : ∃ v, u v ∉ S v := by simpa [hK] using hu.2
    refine mul_eq_zero_of_left
      (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) ?_) _) _
    by_contra h0
    exact hv ⟨_, subset_tsupport _ h0, (extChartAt (𝓡 n) (e v)).right_inv (hu.1 v)⟩
  have hb : ‖kernelTerm i γ (β j) e‖ ≤ δ * (volume K).toReal := by
    rw [hterm]
    refine norm_setIntegral_le_of_norm_le_const hKcpt.measure_lt_top fun u hu => ?_
    rw [hH]
    refine hball ?_ u hu
    have := hj (u p) (hu p (Set.mem_univ p))
    rwa [dist_comm]
  rw [dist_zero_right]
  refine hb.trans_lt ?_
  have : δ * ((volume K).toReal + 1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- Reordering the last arguments of a formal function multiplies it by a factor that the first
arguments do not affect. -/
theorem exists_const_perm_tail {W : GradedSpace} {f : List W.Point → ℂ}
    (hf : f ∈ formalFunctionals W ℂ) {l l' : List W.Point} (h : l.Perm l') :
    ∃ s : ℂ, ∀ pre, f (pre ++ l) = s * f (pre ++ l') := by
  induction h with
  | nil => exact ⟨1, fun _ => (one_mul _).symm⟩
  | @cons x l l' _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun pre => by simpa using hs (pre ++ [x])⟩
  | swap x y l => exact ⟨_, fun pre => hf.2.2 pre l y x⟩
  | trans _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    exact ⟨s * t, fun pre => by rw [hs, ht, mul_assoc]⟩

/-- Moving an argument past a list multiplies a formal function by a sign that depends only on the
part of the argument. -/
theorem exists_const_move {W : GradedSpace} {f : List W.Point → ℂ}
    (hf : f ∈ formalFunctionals W ℂ) (i : W.Index) (A : List W.Point) :
    ∃ s : ℂ, s * s = 1 ∧ ∀ (pre B : List W.Point) (v : W.space i),
      f (pre ++ ⟨i, v⟩ :: (A ++ B)) = s * f (pre ++ A ++ ⟨i, v⟩ :: B) := by
  induction A with
  | nil => exact ⟨1, one_mul 1, fun pre B v => by simp⟩
  | cons y A ih =>
    obtain ⟨s, h1, hs⟩ := ih
    refine ⟨koszulSign ℂ (W.degree i) (W.degree y.1) * s, by
      rw [mul_mul_mul_comm, koszulSign_mul_self, h1, one_mul], fun pre B v => ?_⟩
    have h := hs (pre ++ [y]) B v
    simp only [List.append_assoc, List.singleton_append] at h
    rw [List.cons_append, hf.2.2 pre (A ++ B) ⟨i, v⟩ y, h, List.cons_append, mul_assoc]
    simp

/-- A list of arguments is a reordering of residual arguments followed by boundary fields. -/
theorem exists_perm_residual_boundary
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    ∃ (r : List (GradedSpace.ofDegrees V).Point) (b : List (boundaryFields P).Point),
      l.Perm (residualList r ++ b.map fun x => boundaryPoint V x.2) := by
  induction l with
  | nil => exact ⟨[], [], List.Perm.nil⟩
  | cons x l ih =>
    obtain ⟨r, b, h⟩ := ih
    rcases x with ⟨i | i, v⟩
    · exact ⟨⟨i, v⟩ :: r, b, h.cons _⟩
    · exact ⟨r, ⟨i, v⟩ :: b, (h.cons _).trans List.perm_middle.symm⟩

/-- The value of a formal function on a boundary field followed by any arguments is, up to a factor,
its value on residual arguments followed by that field and other boundary fields. -/
theorem exists_const_front {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ)
    (i : (boundaryFields P).Index)
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    ∃ (r : List (GradedSpace.ofDegrees V).Point) (m : ℕ) (κ : Fin m → (boundaryFields P).Index)
      (β : ∀ k, (boundaryFields P).space (κ k)) (c : ℂ), ∀ a : (boundaryFields P).space i,
        f (⟨Sum.inr i, a⟩ :: l) = c * f (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++
          List.ofFn fun k : Fin (m + 1) =>
            ⟨Sum.inr (Fin.cons (α := fun _ => (boundaryFields P).Index) i κ k),
              Fin.cons (α := fun k => (boundaryFields P).space
                (Fin.cons (α := fun _ => (boundaryFields P).Index) i κ k)) a β k⟩) := by
  obtain ⟨r, b, hl⟩ := exists_perm_residual_boundary l
  obtain ⟨s, hs⟩ := exists_const_perm_tail hf hl
  obtain ⟨t, -, ht⟩ := exists_const_move hf (Sum.inr i) (residualList r)
  refine ⟨r, b.length, fun k => (b.get k).1, fun k => (b.get k).2, s * t, fun a => ?_⟩
  have h1 := hs [⟨Sum.inr i, a⟩]
  simp only [List.singleton_append] at h1
  have h2 := ht [] (b.map fun x => boundaryPoint V x.2) a
  simp only [List.nil_append] at h2
  rw [h1, h2, ← mul_assoc, List.ofFn_succ]
  refine congrArg (s * t * f ·) (congrArg₂ _ rfl (congrArg₂ _ rfl ?_))
  conv_lhs => rw [← List.ofFn_get b, List.map_ofFn]
  rfl

/-- The values of a regular functional tend to zero when a field in front does. -/
theorem IsRegular.tendsto_cons
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ} (hf : IsRegular f)
    (i : (boundaryFields P).Index) (a : ℕ → (boundaryFields P).space i)
    (ha : TendsToZeroSmoothly fun j => stateFieldForm i (a j))
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    Tendsto (fun j => f (⟨Sum.inr i, a j⟩ :: l)) atTop (𝓝 0) := by
  obtain ⟨r, m, κ', b, c, hc⟩ := exists_const_front hf.1 i l
  let κ : Fin (m + 1) → (boundaryFields P).Index := Fin.cons i κ'
  let β : ℕ → ∀ k, (boundaryFields P).space (κ k) := fun j =>
    Fin.cons (α := fun k => (boundaryFields P).space (κ k)) (a j) b
  obtain ⟨q, γ, γ', hγ, hγ', hv⟩ := hf.2 r (m + 1) κ
  have hval : ∀ j, f (⟨Sum.inr i, a j⟩ :: l) =
      c * ((powerKernelValue κ γ (β j) : ℂ) + Complex.I * (powerKernelValue κ γ' (β j) : ℂ)) :=
    fun j => (hc (a j)).trans (congrArg (c * ·)
      ((hv (β j)).trans (boundaryPowerIntegral_eq_kernelValue κ hγ hγ' (β j))))
  simp only [hval]
  have hlim : ∀ {γ₀ : (Fin (m + 1) → P.N) → PowerVector n (m + 1) [⋀^Fin q]→L[ℝ] ℝ},
      IsSmoothKernel γ₀ → Tendsto (fun j => (powerKernelValue κ γ₀ (β j) : ℂ)) atTop (𝓝 0) := by
    intro γ₀ h₀
    have h := (tendsto_powerKernelValue κ h₀ 0 β (fun j k hk => by
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hk
      rfl) ha).ofReal
    simpa using h
  simpa using ((hlim hγ).add ((hlim hγ').const_mul Complex.I)).const_mul c

/-- Distributional functionals, with the two parts of the boundary treated together. -/
theorem isDistributional_iff
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    IsDistributional f ↔
      f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ ∧
        ∀ (i : (boundaryFields P).Index) (a : ℕ → (boundaryFields P).space i),
          TendsToZeroSmoothly (fun j => stateFieldForm i (a j)) →
          ∀ l, Tendsto (fun j => f (⟨Sum.inr i, a j⟩ :: l)) atTop (𝓝 0) := by
  refine and_congr_right fun _ => ⟨?_, fun h q l => ⟨fun α hα => h (Sum.inl q) α hα l,
    fun β hβ => h (Sum.inr q) β hβ l⟩⟩
  rintro h (q | q) a ha l
  · exact (h q l).1 a ha
  · exact (h q l).2 a ha

/-- **Regular functionals are distributional.** -/
theorem IsRegular.isDistributional
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ} (hf : IsRegular f) :
    IsDistributional f :=
  (isDistributional_iff f).2 ⟨hf.1, hf.tendsto_cons⟩

/-- Zero is distributional. -/
theorem isDistributional_zero :
    IsDistributional
      (0 : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :=
  (isDistributional_iff _).2 ⟨zero_mem _, fun _ _ _ _ => tendsto_const_nhds⟩

/-- Sums of distributional functionals are distributional. -/
theorem IsDistributional.add
    {f g : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsDistributional f) (hg : IsDistributional g) : IsDistributional (f + g) := by
  rw [isDistributional_iff] at *
  exact ⟨add_mem hf.1 hg.1, fun i a ha l => by simpa using (hf.2 i a ha l).add (hg.2 i a ha l)⟩

/-- Multiples of distributional functionals are distributional. -/
theorem IsDistributional.smul
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsDistributional f) (c : ℂ) : IsDistributional (c • f) := by
  rw [isDistributional_iff] at *
  exact ⟨Submodule.smul_mem _ c hf.1, fun i a ha l => by simpa using (hf.2 i a ha l).const_mul c⟩

/-- A product of functions tends to zero along arguments in front along which both factors do. -/
theorem tendsto_mul_cons {W : GradedSpace} {f g : List W.Point → ℂ} {i : W.Index}
    {a : ℕ → W.space i} (hf : ∀ l, Tendsto (fun j => f (⟨i, a j⟩ :: l)) atTop (𝓝 0))
    (hg : ∀ l, Tendsto (fun j => g (⟨i, a j⟩ :: l)) atTop (𝓝 0)) (l : List W.Point) :
    Tendsto (fun j => mul f g (⟨i, a j⟩ :: l)) atTop (𝓝 0) := by
  simp only [mul_cons]
  rw [← add_zero (0 : ℂ)]
  refine .add ?_ ?_
  · simpa [mul, insertion] using tendsto_list_sum (splits ℂ l) fun s _ =>
      ((hf s.1).mul_const (g s.2.1)).const_mul s.2.2
  · simpa [mul, insertion] using tendsto_list_sum (splits ℂ l) fun s _ =>
      ((hg s.2.1).const_mul (twist (W.degree i) f s.1)).const_mul s.2.2

/-- **Products of distributional functionals are distributional.** -/
theorem IsDistributional.mul
    {f g : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : IsDistributional f) (hg : IsDistributional g) : IsDistributional (BVBFV.mul f g) := by
  rw [isDistributional_iff] at *
  exact ⟨mul_mem hf.1 hg.1, fun i a ha l => tendsto_mul_cons
    (W := (GradedSpace.ofDegrees V).prod (boundaryFields P)) (hf.2 i a ha) (hg.2 i a ha) l⟩

end BVBFV

end
