/-
The coefficients of a small perturbation in a frame of endomorphisms.
-/
import Canon.Lemmas.BareCurves.Exact.BranchFunctions
import Canon.Lemmas.BareCurves.Exact.MixedFamily
import Canon.Lemmas.BareCurves.Exact.NearFamily
import Canon.Lemmas.BareCurves.Linear.EndoFrame
import Canon.Lemmas.BareCurves.PathLevel.TemplateBounds

/-!
# Small perturbations in a frame of endomorphisms

The part of a small perturbation that its labels do not describe is small and smooth, and it
converges together with the branches.  On a compact set it has coefficients in a frame of the
endomorphisms.  Along bare maps the coefficients are functions on the domains.

## Main results

* `BareCurves.Family.IsNear.isWithin_correctionAt`,
  `BareCurves.Family.IsNear.contMDiff_correctionAt`,
  `BareCurves.Family.IsNear.eventually_isWithin_correctionAt`: the part that is not described.
* `BareCurves.exists_forall_isBranchFunction`: its coefficients along bare maps.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Corrections as a function of three endomorphisms. -/
private def corrected (a : Fin 3 → E →L[ℝ] E) : E →L[ℝ] E :=
  correction (a 0) (a 1) (a 2)

private theorem corrected_conj (T : E ≃L[ℝ] E) (a : Fin 3 → E →L[ℝ] E) :
    corrected (fun j => (T : E →L[ℝ] E) ∘L a j ∘L (T.symm : E →L[ℝ] E)) =
      (T : E →L[ℝ] E) ∘L corrected a ∘L (T.symm : E →L[ℝ] E) := by
  show corrected (fun j => T.conjContinuousAlgEquiv (a j)) = T.conjContinuousAlgEquiv (corrected a)
  simp only [corrected, correction, coefficient, conjugateStructure, map_add, map_sub, map_mul,
    map_one, map_ringInverse]

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]

private theorem contDiffAt_corrected {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {x : X} {a : Fin 3 → E →L[ℝ] E} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100) (h0 : IsWithin σ J δ x (a 0) (J x))
    (h1 : IsWithin σ J δ x (a 1) 0) (h2 : IsWithin σ J δ x (a 2) (J x)) :
    ContDiffAt ℝ ∞ corrected a := by
  have := FiniteDimensional.complete ℝ E
  have hp (v : E) : structureNorm hσ x v = 0 → v = 0 := eq_zero_of_structureNorm_eq_zero hσ
  have hA := (isWithin_iff_structureNorm hσ hδ).1 h0
  have hC := (isWithin_zero_iff_structureNorm hσ hδ).1 h1
  have hB := (isWithin_iff_structureNorm hσ hδ).1 h2
  exact (contDiffAt_correction (isUnit_one_add_of_le hp (by linarith) hC)
    (isUnit_add (structureNorm_apply hσ hJ) hp (by linarith)
      (apply_correction_le (structureNorm_apply hσ hJ) hp hδ hδ' hA hB hC).1 hB)).comp a
        (f := fun a : Fin 3 → E →L[ℝ] E => (a 0, a 1, a 2)) (by fun_prop)

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {L : Set X}

section Near

variable {Λ : Family σ J J₀ L} {m₀ : ℕ} {R₀ : Fin m₀ → EndoField E X}
  {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} {δ : ℝ} (h : Λ.IsNear R₀ D δ)
  (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t)) (hδ : 0 ≤ δ)
  (hδ' : δ ≤ 1 / 100) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
include h hJ hσ hδ hδ' ht

/-- What the labels do not describe is small. -/
theorem Family.IsNear.isWithin_correctionAt (u : BareMap L) (k p x) :
    IsWithin (σ t) (J t) (10 * δ) x (Λ.correctionAt R₀ D t u k p x) 0 :=
  (isWithin_mixedStructure (hJ t) (hσ t)
    ((h.isSmoothFamily t).isAlmostComplexStructure.comp_self x) (Λ.comp_self t u k p x) hδ hδ'
    (h.isWithin t ht x) (h.isWithin_branch t ht u k p x) (h.isWithin_label t ht u k p x)
    (h.isWithin_label t ht u k p x) ⟨le_rfl, zero_le_one⟩).2.2.1

omit hJ hσ hδ hδ' ht [FiniteDimensional ℝ E] in
/-- The fields that determine it are smooth. -/
private theorem Family.IsNear.contMDiffAt (u : BareMap L) (k : Fin Λ.number) (q : u.carrier × X)
    (i : Fin 3) : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (![fun _ => J₀ t, fun p x => ∑ j, D.label t u k p j • R₀ j x, Λ.branch t u k] i q.1 q.2))
      q := by
  fin_cases i
  exacts [((h.isSmoothFamily t).isAlmostComplexStructure.contMDiff q.2).comp q contMDiffAt_snd,
    contMDiffAt_sum_smul (D.contMDiff t u k q.1) fun j => h.isTemplate.isSmoothEndoAt j q.2,
    Λ.contMDiff t u k q]

/-- The operation is smooth at the fields of a family near `J`. -/
private theorem Family.IsNear.contDiffAt_corrected (u : BareMap L) (k : Fin Λ.number)
    (q : u.carrier × X) : ContDiffAt ℝ ∞ corrected fun i => structureAt
      (![fun _ => J₀ t, fun p x => ∑ j, D.label t u k p j • R₀ j x, Λ.branch t u k] i q.1) q.2 :=
  BareCurves.contDiffAt_corrected (hJ t) (hσ t) hδ hδ' (h.isWithin t ht q.2)
    (h.isWithin_label t ht u k q.1 q.2) (h.isWithin_branch t ht u k q.1 q.2)

/-- What the labels do not describe is smooth. -/
theorem Family.IsNear.contMDiff_correctionAt (u : BareMap L) (k : Fin Λ.number) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (Λ.correctionAt R₀ D t u k q.1 q.2) := by
  have h1 (q : u.carrier × X) : corrected (fun i => structureAt
      (![fun _ => J₀ t, fun p x => ∑ j, D.label t u k p j • R₀ j x, Λ.branch t u k] i q.1) q.2) =
        Λ.correctionAt R₀ D t u k q.1 q.2 := rfl
  simp only [← h1]
  exact fun q => contMDiffAt_of_conj corrected_conj (h.contMDiffAt u k q)
    (h.contDiffAt_corrected hJ hσ hδ hδ' ht u k q)

/-- It **converges** with the branches and their labels. -/
theorem Family.IsNear.eventually_isWithin_correctionAt {ι : Type*} {l : Filter ι} {u : BareMap L}
    {P : Finset u.carrier} {b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
    {k : ι → Fin Λ.number} {k₀ : Fin Λ.number} (hb : Tendsto (fun a => (b a).1) l (𝓝 t))
    (hk : Λ.IsBranchLimit D l t P b k k₀) {O : Set u.carrier} (hO : IsOpen O) (hP : ↑P ⊆ O)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in l, ∀ p ∉ O, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (Λ.correctionAt R₀ D (b a).1 (b a).2.1 (k a) ((b a).2.2 p) x)
        (Λ.correctionAt R₀ D t u k₀ p x) := by
  obtain ⟨η, hη, h1⟩ := exists_forall_isWithin_of_conj corrected_conj (hJ t) (hσ t)
    (hO.isClosed_compl.isCompact.prod hK)
    (fun i q _ => (h.contMDiffAt u k₀ q i).continuousAt)
    (fun q _ => (h.contDiffAt_corrected hJ hσ hδ hδ' ht u k₀ q).continuousAt) hε
  obtain ⟨c, hc, h2⟩ := h.isTemplate.exists_forall_isWithin_sum (hJ t) (hσ t) hη
  filter_upwards [hk O hO hP K hK (min c η) (lt_min hc hη),
    hb.eventually ((h.isSmoothFamily t).eventually_forall_isWithin (hJ t) (hσ t) hK hη)]
    with a h3 h4 p hp x hx
  obtain ⟨h5, h6⟩ := h3 p hp
  refine h1 (p, x) ⟨hp, hx⟩ ![J₀ (b a).1 x, ∑ j, D.label (b a).1 (b a).2.1 (k a) ((b a).2.2 p) j •
    R₀ j x, Λ.branch (b a).1 (b a).2.1 (k a) ((b a).2.2 p) x] fun i => ?_
  fin_cases i
  exacts [h4 x hx, h2 _ _ (h5.trans (min_le_left _ _)) x,
    isWithin_mono (hσ t) (by positivity) (min_le_right _ _) (h6 x hx)]

end Near

/-- The values of maps that tend to `u` converge along points. -/
private theorem tendsto_value [T2Space X] {ι : Type 1} {l : Filter ι} {t : ℝ} {u : BareMap L}
    {P : Finset u.carrier} {b : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
    (hb : Tendsto b l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) {O : Set u.carrier} (hO : IsOpen O)
    (hP : ↑P ⊆ O) {p : ι → u.carrier} (hp : ∀ k, p k ∉ O) {p₀ : u.carrier}
    (hp₀ : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun k => (b k).2.1.toFun ((b k).2.2 (p k))) l (𝓝 (u.toFun p₀)) := by
  refine (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E))
    (u.toFun p₀)).tendsto_right_iff.2 fun χ _ => ?_
  have h1 := (Sheets.convergesOff_comp hb χ.continuous).tendsto
    (χ.continuous.comp u.continuous_toFun) hO hP hp hp₀
  exact (h1.eventually_ne (by simp)).mono fun k hk => subset_tsupport _ hk

/-- A constant for the coefficients in a frame serves for all times of an interval. -/
private theorem exists_forall_abs_sub_le {q : ℕ} {c : Fin q → ∀ x : X,
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) →ₗ[ℝ] ℝ}
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    {K : Set X} (hK : IsCompact K) (hcK : ∀ j, ∀ x ∉ K, c j x = 0)
    (hc : ∀ t, ∃ C, ∀ j x, ∀ ε, 0 ≤ ε → ∀ B B', IsWithin (σ t) (J t) ε x B B' →
      |c j x B - c j x B'| ≤ C * ε) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x, ∀ ε, 0 ≤ ε → ∀ B B', IsWithin (σ t) (J t) ε x B B' →
      |c j x B - c j x B'| ≤ C * ε := by
  refine isCompact_Icc.induction_on (p := fun S => ∃ C, 0 ≤ C ∧ ∀ t ∈ S, ∀ j x, ∀ ε, 0 ≤ ε →
    ∀ B B', IsWithin (σ t) (J t) ε x B B' → |c j x B - c j x B'| ≤ C * ε) ⟨0, le_rfl, by simp⟩
    (fun S S' hS ⟨C, hC, h⟩ => ⟨C, hC, fun t ht => h t (hS ht)⟩)
    (fun S S' ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨C + C', by positivity, fun t ht j x ε hε B B' hB => ?_⟩)
    fun t₀ _ => ?_
  · obtain ht | ht := ht
    · exact (h t ht j x ε hε B B' hB).trans (by gcongr; linarith)
    · exact (h' t ht j x ε hε B B' hB).trans (by gcongr; linarith)
  · obtain ⟨C, hC⟩ := hc t₀
    obtain ⟨_, -, N, hN, ht₀, h⟩ := hσ'.exists_nearby (hJ t₀) hσ hK one_pos
    refine ⟨N, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds ht₀), |C| * 2, by positivity,
      fun t ht j x ε hε B B' hB => ?_⟩
    by_cases hx : x ∈ K
    · refine (hC j x (2 * ε) (by positivity) B B' ((h t ht x hx).2 B B' ε hB)).trans ?_
      rw [mul_assoc]
      gcongr
      exact le_abs_self C
    · rw [hcK j x hx, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, abs_zero]
      positivity

section Frame

variable {q : ℕ} {c : Fin q → ∀ x : X,
    (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) →ₗ[ℝ] ℝ}
  (hc : ∀ {Q : Type} [TopologicalSpace Q] (g : Q → X)
    (B : ∀ q, TangentSpace 𝓘(ℝ, E) (g q) →L[ℝ] TangentSpace 𝓘(ℝ, E) (g q)),
    (Continuous fun q => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) (g q)
      (B q)) → ∀ j, Continuous fun q => c j (g q) (B q))
  {C : ℝ} (hC : 0 ≤ C) (hcC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j x, ∀ ε, 0 ≤ ε → ∀ B B',
    IsWithin (σ t) (J t) ε x B B' → |c j x B - c j x B'| ≤ C * ε)
  {Λ : Family σ J J₀ L} {m₀ : ℕ} {R₀ : Fin m₀ → EndoField E X}
  {D : Labels σ J L Λ.number (Fin m₀ → ℝ)} {δ : ℝ} (h : Λ.IsNear R₀ D δ)
  (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t)) (hδ : 0 ≤ δ)
  (hδ' : δ ≤ 1 / 100) {ρ : ℝ → BareMap L → ℝ} (hρ : IsMapContinuous σ J L ρ)
  (hρ' : ∀ t u, ρ t u ∈ Icc (0 : ℝ) 1) (hρ0 : ∀ t ∉ Icc (0 : ℝ) 1, ∀ u, ρ t u = 0)

include hc hC hcC h hJ hσ hδ hδ' hρ hρ' hρ0 in
/-- The coefficients of what the labels do not describe are **functions on the branches**. -/
private theorem isBranchFunction [T2Space X] {B : ℝ} (hB : C * (10 * δ) ≤ B) :
    Sheets.IsBranchFunction Λ D (fun t u k j p =>
      ρ t u * c j (u.toFun p) (Λ.correctionAt R₀ D t u k p (u.toFun p))) B := by
  have h1 (t u k j p) :
      |ρ t u * c j (u.toFun p) (Λ.correctionAt R₀ D t u k p (u.toFun p))| ≤ ρ t u * B := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [abs_mul, abs_of_nonneg (hρ' t u).1]
      have h2 := hcC t ht j _ _ (by positivity) _ _
        (h.isWithin_correctionAt hJ hσ hδ hδ' ht u k p (u.toFun p))
      rw [map_zero, sub_zero] at h2
      exact mul_le_mul_of_nonneg_left (h2.trans hB) (hρ' t u).1
    · simp [hρ0 t ht u]
  have h2 (t u k j) : Continuous fun p =>
      ρ t u * c j (u.toFun p) (Λ.correctionAt R₀ D t u k p (u.toFun p)) := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact continuous_const.mul (hc _ _ ((h.contMDiff_correctionAt hJ hσ hδ hδ' ht u
        k).continuous.comp (continuous_id.prodMk u.continuous_toFun)) j)
    · simpa [hρ0 t ht u] using continuous_const
  refine ⟨h2, fun t u k j p => (h1 t u k j p).trans (mul_le_of_le_one_left
    ((by positivity : 0 ≤ C * (10 * δ)).trans hB) (hρ' t u).2), fun {ι l t u P b k k₀} hb hk j =>
      convergesOff_of_tendsto (h2 t u k₀ j) fun l' hl O hO hP p hp p₀ hp₀ => ?_⟩
  have h3 := (hρ t u P).comp (hb.mono_left hl)
  by_cases h0 : ρ t u = 0
  · rw [h0, zero_mul]
    exact squeeze_zero_norm (fun a => h1 _ _ _ j _) (by simpa [h0] using h3.mul_const B)
  have ht : t ∈ Icc (0 : ℝ) 1 := by_contra fun ht => h0 (hρ0 t ht u)
  let χ : SmoothBumpFunction 𝓘(ℝ, E) (u.toFun p₀) := Classical.arbitrary _
  have h4 := tendsto_value (hb.mono_left hl) hO hP hp hp₀
  have h5 : Continuous fun q : u.carrier × X => c j q.2 (Λ.correctionAt R₀ D t u k₀ q.1 q.2) :=
    hc _ _ (h.contMDiff_correctionAt hJ hσ hδ hδ' ht u k₀).continuous j
  refine h3.mul (((h5.tendsto (p₀, u.toFun p₀)).comp (hp₀.prodMk_nhds h4)).congr_dist
    (Metric.tendsto_nhds.2 fun ε hε => ?_))
  filter_upwards [(h.eventually_isWithin_correctionAt hJ hσ hδ hδ' ht (tendsto_fst.comp hb) hk hO hP
    χ.hasCompactSupport (ε := ε / (C + 1)) (by positivity)).filter_mono hl,
    h4 χ.tsupport_mem_nhds] with a h6 h7
  rw [Real.dist_0_eq_abs, abs_dist, dist_comm, Real.dist_eq]
  refine (hcC t ht j _ _ (by positivity) _ _ (h6 _ (hp a) _ h7)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

end Frame

variable (L) in
/-- **The coefficients of a small perturbation** along bare maps, in a frame of the endomorphisms on
the compact set `K`, are small functions on the branches.  They are cut off by the function `ρ`. -/
theorem exists_forall_isBranchFunction [T2Space X]
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    {K : Set X} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ (q : ℕ) (F : Fin q → EndoField E X), ∃ B > 0, ∃ δ > 0, (∀ j x, IsSmoothEndoAt (F j) x) ∧
      (∃ C, IsCompact C ∧ ∀ j, ∀ x ∉ C, F j x = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Fin q → ℝ, (∀ j, |y j| ≤ B) → ∀ x,
        IsWithin (σ t) (J t) η x (∑ j, y j • F j x) 0) ∧
      ∀ {J₀ : ℝ → EndoField E X} (Λ : Family σ J J₀ L) {m₀ : ℕ} (R₀ : Fin m₀ → EndoField E X)
        (D : Labels σ J L Λ.number (Fin m₀ → ℝ)), Λ.IsNear R₀ D δ →
      ∀ ρ : ℝ → BareMap L → ℝ, IsMapContinuous σ J L ρ → (∀ t u, ρ t u ∈ Icc (0 : ℝ) 1) →
        (∀ t ∉ Icc (0 : ℝ) 1, ∀ u, ρ t u = 0) →
      ∃ f : ℝ → ∀ u : BareMap L, Fin Λ.number → Fin q → u.carrier → ℝ,
        Sheets.IsBranchFunction Λ D f B ∧
        (∀ t u k p, u.toFun p ∈ K → ∑ j, f t u k j p • F j (u.toFun p) =
          ρ t u • Λ.correctionAt R₀ D t u k p (u.toFun p)) ∧
        ∀ t u k p, Λ.correctionAt R₀ D t u k p (u.toFun p) = 0 → ∀ j, f t u k j p = 0 := by
  obtain ⟨q, F, c, hF, ⟨C₀, hC₀, h0⟩, hc, hcK, hc'⟩ := exists_endoFrame (E := E) hK
  have hJ' (t) := (hJ t).isAlmostComplexStructure
  obtain ⟨C, hC, h1⟩ := exists_forall_abs_sub_le hJ hσ hσ' hC₀ (fun j x hx => (h0 j x hx).2)
    fun t => hc' (σ t) (J t) (hJ' t) (hσ t)
  obtain ⟨C', hC', h2⟩ := IsTemplate.exists_forall_isWithin_mul_norm (L := ∅)
    ⟨hF, C₀, hC₀, disjoint_empty _, fun j x hx => (h0 j x hx).1⟩ hJ hσ hσ'
  obtain ⟨δ, hδ, hδ', h3⟩ : ∃ δ > 0, δ ≤ 1 / 100 ∧ δ ≤ η / (C' + 1) / (10 * (C + 1)) :=
    ⟨min _ _, by positivity, min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity)] at h3
  refine ⟨q, F, η / (C' + 1), by positivity, δ, hδ, hF, ⟨C₀, hC₀, fun j x hx => (h0 j x hx).1⟩,
    fun t ht y hy x => ?_, fun Λ m₀ R₀ D h ρ hρ hρ' hρ0 => ⟨_, isBranchFunction hc hC h1 h hJ' hσ
      hδ.le hδ' hρ hρ' hρ0 (by linarith), fun t u k p hp => ?_, fun t u k p hp j => ?_⟩⟩
  · refine isWithin_mono (hσ t) (by positivity) ?_ (h2 t ht y x)
    have h4 : ‖y‖ ≤ η / (C' + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 hy
    rw [le_div_iff₀ (by positivity)] at h4
    linarith [norm_nonneg y]
  · simp only [mul_smul, ← Finset.smul_sum, hcK _ hp]
  · simp only [hp, map_zero, mul_zero]

end BareCurves
