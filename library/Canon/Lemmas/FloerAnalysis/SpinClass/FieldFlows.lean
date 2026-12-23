/-
The lower and the upper handlebody flow of a compatible field.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerFlow
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.Manifold.ChartLinearChange

/-!
# The flows of a compatible field

The opposite of a compatible field is compatible with the diagram in which the two sides and the
two families of circles change places.  So a compatible field gives a flow of the lower handlebody
and, read backwards, one of the upper handlebody.

## Main results

* `FloerAnalysis.SpinClass.isCompatibleField_neg`
* `FloerAnalysis.SpinClass.exists_lowerFlow`
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {w : ∀ q : M, TangentSpace (𝓡 3) q}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A standard zero of index `k` is one of index `3 - k` of the opposite field. -/
theorem hasStandardZero_neg {p : M} {k : ℕ} (h : HasStandardZero w p k) (hk : k ≤ 3) :
    HasStandardZero (fun q => -w q) p (3 - k) := by
  obtain ⟨e, he, hp, h0, hw⟩ := h
  set P : R3 ≃L[ℝ] R3 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toContinuousLinearEquiv
  have hP : ∀ y : R3, ∀ i, P y i = y i.rev := fun y i => by
    simp [P, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have he' := Manifold.trans_continuousLinearEquiv_mem_maximalAtlas (n := ∞) he P
  refine ⟨e.trans P.toHomeomorph.toOpenPartialHomeomorph, he', ⟨hp, trivial⟩, ?_, fun q hq => ?_⟩
  · show P (e p) = 0
    rw [h0, map_zero]
  have hqs : q ∈ e.source := hq.1
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
    mdifferentiableAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le (by simp) he) hqs
  have hc := mfderiv_comp q (g := P) P.differentiableAt.mdifferentiableAt hd
  rw [mfderiv_eq_fderiv, P.fderiv] at hc
  show mfderiv (𝓡 3) (𝓡 3) (P ∘ e) q (-w q) = _
  rw [hc]
  show P (mfderiv (𝓡 3) (𝓡 3) e q (-w q)) = _
  have hv : (mfderiv (𝓡 3) (𝓡 3) e q (-w q) : R3) =
      -WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * e q i := by
    rw [← show (mfderiv (𝓡 3) (𝓡 3) e q (w q) : R3) = _ from hw q hqs]
    exact map_neg _ _
  erw [hv]
  rw [map_neg]
  ext i
  show -(P _ i) = _ * P (e q) i
  rw [hP, hP]
  fin_cases i <;> interval_cases k <;> simp [Fin.rev]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A trajectory run backwards is one of the opposite field. -/
theorem isMIntegralCurve_comp_neg {γ : ℝ → M} (h : IsMIntegralCurve γ w) :
    IsMIntegralCurve (fun t => γ (-t)) fun q => -w q := by
  have h' := h.comp_mul (-1)
  rw [neg_one_smul] at h'
  have e : γ ∘ (fun t : ℝ => t * -1) = fun t => γ (-t) := funext fun t => by simp
  rw [e] at h'
  exact h'

/-- **The opposite field.**  It is compatible with the diagram turned upside down. -/
theorem isCompatibleField_neg (hw : IsCompatibleField H₁ H₂ α β w) :
    IsCompatibleField H₂ H₁ β α fun q => -w q := by
  obtain ⟨hwc, a₀, b₀, a, b, f, c, ha, hb, hai, hbi, ha₀, hb₀, hZ, ⟨h0, h1, h2, h3⟩, hf, hpos,
    ⟨hc, hlt, hgt⟩, hα, hβ⟩ := hw
  have hcirc : ∀ {H K : Set M} {l₁ l₂ : Filter ℝ} (w' : ∀ q : M, TangentSpace (𝓡 3) q) (p : M),
      Tendsto (fun t : ℝ => -t) l₂ l₁ →
      ∀ q ∈ H ∩ K, (∃ γ : ℝ → M, IsMIntegralCurve γ w' ∧ γ 0 = q ∧ Tendsto γ l₁ (𝓝 p)) →
        ∃ γ : ℝ → M, IsMIntegralCurve γ (fun q => -w' q) ∧ γ 0 = q ∧ Tendsto γ l₂ (𝓝 p) := by
    rintro H K l₁ l₂ w' p hl q - ⟨γ, hγ, hγ0, hlim⟩
    exact ⟨fun t => γ (-t), isMIntegralCurve_comp_neg hγ, by simpa using hγ0, hlim.comp hl⟩
  refine ⟨ContMDiff.neg_section hwc, b₀, a₀, b, a, fun q => -f q, -c, hb, ha, hbi, hai, hb₀, ha₀,
    fun q => by simpa only [neg_eq_zero, union_comm (insert b₀ (range b))] using hZ q,
    ⟨by simpa using hasStandardZero_neg h3 le_rfl,
      fun j => by simpa using hasStandardZero_neg (h2 j) (by norm_num),
      fun i => by simpa using hasStandardZero_neg (h1 i) (by norm_num),
      by simpa using hasStandardZero_neg h0 (by norm_num)⟩,
    hf.neg, fun q hq => ?_, ⟨fun q hq => by simp [hc q hq.symm],
      fun q hq => neg_lt_neg (hgt q hq), fun q hq => neg_lt_neg (hlt q hq)⟩, fun j => ?_, fun i => ?_⟩
  · have h := hpos q (neg_ne_zero.1 hq)
    show 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-f) q (-w q))
    have e : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-f) q (-w q)) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)) := by
      rw [mfderiv_neg]
      exact (congrArg Neg.neg (map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q) (w q))).trans (neg_neg _)
    exact e ▸ h
  · rw [hβ j, inter_comm H₂ H₁]
    ext q
    constructor
    · rintro ⟨hq, h⟩
      exact ⟨hq, hcirc w _ tendsto_neg_atBot_atTop q hq h⟩
    · rintro ⟨hq, h⟩
      refine ⟨hq, ?_⟩
      have := hcirc (fun q => -w q) (b j) tendsto_neg_atTop_atBot q hq h
      simpa only [neg_neg] using this
  · rw [hα i, inter_comm H₂ H₁]
    ext q
    constructor
    · rintro ⟨hq, h⟩
      exact ⟨hq, hcirc w _ tendsto_neg_atTop_atBot q hq h⟩
    · rintro ⟨hq, h⟩
      refine ⟨hq, ?_⟩
      have := hcirc (fun q => -w q) (a i) tendsto_neg_atBot_atTop q hq h
      simpa only [neg_neg] using this

/-- **The flow of the lower handlebody.** -/
theorem exists_lowerFlow [T2Space M] [CompactSpace M] (hw : IsCompatibleField H₁ H₂ α β w)
    (hH : H₁ ∪ H₂ = univ) :
    ∃ F : LowerFlow w g, F.below = H₁ ∧ F.level = H₁ ∩ H₂ ∧ ∀ i, F.circle i = range (α i) := by
  obtain ⟨hwc, a₀, b₀, a, b, f, c, ha, hb, hai, -, ha₀, -, hZ, ⟨h0, h1, -, -⟩, hf, hpos,
    ⟨hc, hlt, hgt⟩, hα, -⟩ := hw
  obtain ⟨Θ, hΘs, hΘ0, hint, hadd, huniq⟩ := exists_flow hwc
  obtain ⟨e₀, he₀, he₀0, hlin₀⟩ := exists_isLinearIn h0
  choose e he he0 hlin using fun i => exists_isLinearIn (h1 i)
  have hmem : ∀ q, q ∈ H₁ ∨ q ∈ H₂ := fun q => hH.ge (mem_univ q)
  have hbelow : {q | f q ≤ c} = H₁ := Set.ext fun q => by
    refine ⟨fun h => by_contra fun h1 => ?_, fun h1 => ?_⟩
    · exact (hgt q ⟨(hmem q).resolve_left h1, h1⟩).not_ge h
    · by_cases h2 : q ∈ H₂
      exacts [(hc q ⟨h1, h2⟩).le, (hlt q ⟨h1, h2⟩).le]
  have hlevel : {q | f q = c} = H₁ ∩ H₂ := Set.ext fun q => by
    refine ⟨fun h => ⟨hbelow.le h.le, by_contra fun h2 => ?_⟩, fun h => hc q h⟩
    exact (hlt q ⟨hbelow.le h.le, h2⟩).ne h
  have hZfin : {q | w q = 0}.Finite :=
    (((finite_range a).insert a₀).union ((finite_range b).insert b₀)).subset fun q hq => (hZ q).1 hq
  let F : LowerFlow w g :=
    { Θ, contMDiff := hΘs, flow_zero := hΘ0, integral := hint, flow_add := hadd,
      field_smooth := hwc, f, c, f_smooth := hf, increasing := hpos, a₀, a, e₀, e,
      finite := hZfin,
      zero_iff := fun q hq => by
        rw [hZ q]
        refine ⟨fun h => h.elim (fun h => h.imp id fun ⟨i, h⟩ => ⟨i, h.symm⟩) fun h => ?_,
          fun h => Or.inl (h.imp id fun ⟨i, h⟩ => ⟨i, h.symm⟩)⟩
        exact absurd hq (hgt q (hb h)).not_ge
      field_a₀ := (hZ _).2 (Or.inl (mem_insert _ _))
      field_a := fun i => (hZ _).2 (Or.inl (mem_insert_of_mem _ (mem_range_self i)))
      a₀_lt := hlt _ (ha (mem_insert _ _))
      a_lt := fun i => hlt _ (ha (mem_insert_of_mem _ (mem_range_self i)))
      injective := hai
      a₀_ne := fun i h => ha₀ ⟨i, h⟩
      mem_e₀ := he₀, e₀_a₀ := he₀0
      linear₀ := by simpa using hlin₀
      mem_e := he, e_a := he0
      linear := fun i => (show (fun j : Fin 3 => if (j : ℕ) < 1 then (-1 : ℝ) else 1) = ![-1, 1, 1]
        from funext fun j => by fin_cases j <;> simp) ▸ hlin i }
  refine ⟨F, hbelow, hlevel, fun i => ?_⟩
  rw [hα i]
  ext q
  refine ⟨fun ⟨hq, h⟩ => ⟨hlevel.le hq, _, hint q, hΘ0 q, h⟩, ?_⟩
  rintro ⟨hq, γ, hγ, rfl, h⟩
  exact ⟨hlevel.ge hq, h.congr fun t => huniq γ hγ t⟩

end FloerAnalysis.SpinClass
